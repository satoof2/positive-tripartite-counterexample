import V014SmallDefs

namespace MinusOne.V014.Torus6

private abbrev Mask := BitVec 576
private abbrev Axis := Fin 24
private abbrev Layer := Fin 36

private def bit (x : Mask) (i j : Axis) : Bool := x[24*i.val + j.val]'(by omega)

private def rowMask (a : Axis) : Mask := BitVec.ofNat 576 ((2^24-1) <<< (24*a.val))

private def tile (pattern : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => (tile pattern n <<< 24) ||| pattern

private theorem tile_bit (pattern : Nat) (small : pattern < 2^24) (i j : Nat)
    (hj : j < 24) (n : Nat) (hi : i < n) :
    (tile pattern n).testBit (24*i+j) = pattern.testBit j := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [tile, Nat.testBit_shiftLeft, show ¬ j ≥ 24 by omega]
    | succ i =>
      have idx : 24*(i+1)+j ≥ 24 := by omega
      have cancel : 24*(i+1)+j-24 = 24*i+j := by omega
      have vanishes : pattern.testBit (24*(i+1)+j) = false := by
        apply Nat.testBit_lt_two_pow
        exact Nat.lt_of_lt_of_le small (Nat.pow_le_pow_right (by decide) idx)
      simp only [tile,Nat.testBit_or,Nat.testBit_shiftLeft,decide_eq_true idx,
        Bool.true_and,cancel,vanishes,Bool.or_false]
      exact ih i (by omega)

private def colMask (b : Axis) : Mask := BitVec.ofNat 576 (tile (2^b.val) 24)

private theorem bit_ofNat (n : Nat) (i j : Axis) :
    bit (BitVec.ofNat 576 n) i j = n.testBit (24*i.val+j.val) := by
  change (BitVec.ofNat 576 n).getLsbD _ = _
  rw [BitVec.getLsbD_ofNat]
  simp [show 24*i.val+j.val < 576 by omega]

private theorem row_bit (a i j : Axis) : bit (rowMask a) i j = decide (i = a) := by
  rw [rowMask,bit_ofNat,Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one]
  simp only [Fin.ext_iff]
  by_cases h : i.val = a.val
  · simp [h, show 24*a.val+j.val ≥ 24*a.val by omega]; omega
  · by_cases le : 24*i.val+j.val ≥ 24*a.val
    · simp [le,h,show ¬ 24*i.val+j.val-24*a.val < 24 by omega]
    · simp [le,h]

private theorem col_bit (b i j : Axis) : bit (colMask b) i j = decide (j = b) := by
  rw [colMask,bit_ofNat,tile_bit _ (Nat.pow_lt_pow_of_lt (by decide) b.isLt) _ _ j.isLt _ i.isLt,
    Nat.testBit_two_pow]
  simp [Fin.ext_iff,eq_comm]

private theorem bit_and (x y : Mask) (i j) : bit (x &&& y) i j = (bit x i j && bit y i j) := by simp [bit]
private theorem bit_or (x y : Mask) (i j) : bit (x ||| y) i j = (bit x i j || bit y i j) := by simp [bit]
private theorem bit_xor (x y : Mask) (i j) : bit (x ^^^ y) i j = (bit x i j ^^ bit y i j) := by simp [bit]
private theorem bit_not (x : Mask) (i j) : bit (~~~x) i j = !bit x i j := by simp [bit]
private theorem bit_zero (i j) : bit (0#576) i j = false := by simp [bit]

private def point (c : FaceCell) (k : Layer) : Mask :=
  if k = c.2.2 then rowMask c.1 &&& colMask c.2.1 else 0

private def digit (b : Bool) : Int := if b then 1 else 0

private theorem point_bit (c : FaceCell) (i j k) :
    faceCoeff c i j k = digit (bit (point c k) i j) := by
  by_cases h : k = c.2.2 <;> simp [faceCoeff, point,h,bit_zero,bit_and,row_bit,col_bit,digit]

/-- The three pre-cancellation terms of a unit edge form: plus, plus, minus. -/
private def terms (key : TorusEdge) (k : Layer) : Mask × Mask × Mask :=
  match key with
  | .ab a b =>
    (rowMask a &&& colMask b, if k.val = 12+a.val then rowMask b else 0,
      if k.val = 12+a.val then colMask b else 0)
  | .ac a t => if k = t then (rowMask a,0,colMask a) else (0,0,0)
  | .bc b t => if k = t then (colMask b,0,rowMask b) else (0,0,0)

private theorem terms_value (e : Edge) (i j : Axis) (k : Layer) :
    let u := terms (edgeKey e) k
    edgeCoeff e i j k = digit (bit u.1 i j) + digit (bit u.2.1 i j) - digit (bit u.2.2 i j) := by
  unfold edgeCoeff
  cases edgeKey e with
  | ab a b =>
    change (if i = a then (if j = b then (1:Int) else 0) else 0) -
      (-(if i = b then (if k = ⟨12+a.val,by omega⟩ then 1 else 0) else 0)) +
      (-(if j = b then (if k = ⟨12+a.val,by omega⟩ then 1 else 0) else 0)) = _
    by_cases h : k.val = 12+a.val <;>
      simp [terms,h,bit_zero,bit_and,row_bit,col_bit,digit,Fin.ext_iff] <;>
      (repeat' split) <;> omega
  | ac a t =>
    change 0 - (-(if i = a then (if k = t then (1:Int) else 0) else 0)) +
      (-(if j = a then (if k = t then 1 else 0) else 0)) = _
    by_cases h : k = t <;> simp [terms,h,bit_zero,row_bit,col_bit,digit] <;> omega
  | bc b t =>
    change 0 - (if i = b then (if k = t then (1:Int) else 0) else 0) +
      (if j = b then (if k = t then 1 else 0) else 0) = _
    by_cases h : k = t <;> simp [terms,h,bit_zero,row_bit,col_bit,digit] <;> omega

private structure LayerState where
  seen : Mask
  twice : Mask
  bad : Mask

private def increment (k : Layer) (e : Edge) (s : LayerState) : LayerState :=
  let (a,b,c) := terms (edgeKey e) k
  let u := point (upperCell e) k
  let l := point (lowerCell e) k
  let overlap := (a &&& b) ||| (c &&& u) ||| (c &&& l) ||| (u &&& l)
  let hit := (a ||| b) ^^^ (c ||| u ||| l)
  ⟨s.seen ||| hit, s.twice ||| (s.seen &&& hit), s.bad ||| overlap ||| (s.twice &&& hit)⟩

private def scan (k : Layer) : List Edge → LayerState
  | [] => ⟨0,0,0⟩
  | e :: es => increment k e (scan k es)

private def charge (i j : Axis) (k : Layer) (e : Edge) :=
  magnitude (edgeResidual edgeCoeff upperCell lowerCell e i j k)

private theorem charge_eq (i j k e) :
    charge i j k e = magnitude (digit (bit (terms (edgeKey e) k).1 i j) +
      digit (bit (terms (edgeKey e) k).2.1 i j) - digit (bit (terms (edgeKey e) k).2.2 i j)
      - digit (bit (point (upperCell e) k) i j) - digit (bit (point (lowerCell e) k) i j)) := by
  unfold charge edgeResidual
  rw [terms_value, point_bit, point_bit]

private theorem scan_sum (k : Layer) (i j : Axis) (es : List Edge)
    (ok : bit (scan k es).bad i j = false) :
    (es.map (charge i j k)).sum =
      digit (bit (scan k es).seen i j) + digit (bit (scan k es).twice i j) := by
  induction es with
  | nil => simp [scan,bit_zero,digit]
  | cons e es ih =>
    simp only [scan, increment, bit_or, bit_and, bit_xor, Bool.or_eq_false_iff] at ok ⊢
    have prev := ih ok.1.1
    simp only [List.map_cons,List.sum_cons,prev]
    rw [charge_eq]
    generalize bit (terms (edgeKey e) k).1 i j = a at *
    generalize bit (terms (edgeKey e) k).2.1 i j = b at *
    generalize bit (terms (edgeKey e) k).2.2 i j = c at *
    generalize bit (point (upperCell e) k) i j = u at *
    generalize bit (point (lowerCell e) k) i j = l at *
    generalize bit (scan k es).seen i j = s at *
    generalize bit (scan k es).twice i j = t at *
    cases a <;> cases b <;> cases c <;> cases u <;> cases l <;> cases s <;> cases t <;>
      simp_all [digit,magnitude] <;> decide

private theorem sum_append (xs ys : List Int) : (xs ++ ys).sum = xs.sum + ys.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih,Int.add_assoc]

private theorem sum_as_list (f : Fin n → Int) :
    axisSum n f = ((List.finRange n).map f).sum := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [axisSum,List.finRange_succ_last,List.map_append,List.map_map,
      List.map_cons,List.map_nil,sum_append,List.sum_cons,List.sum_nil,Int.add_zero]
    rw [ih]; rfl

private def gather (xs : List α) (f : α → Mask) : Mask :=
  xs.foldr (fun a m => f a ||| m) 0

private theorem gather_mem (xs : List α) (f : α → Mask) (a : α) (ha : a ∈ xs)
    (i j : Axis) (h : bit (f a) i j = true) : bit (gather xs f) i j = true := by
  induction xs with
  | nil => contradiction
  | cons b xs ih =>
    change bit (f b ||| gather xs f) i j = true
    rw [bit_or]
    rcases List.mem_cons.mp ha with eq | tail
    · simp [← eq,h]
    · simp [ih tail]

private def indices := List.finRange 24
private theorem in_indices (i : Axis) : i ∈ indices := by
  have idx : i.val < (List.finRange 24).length := by simp
  simpa [indices] using List.getElem_mem (l := List.finRange 24) idx

private def diagMask := gather indices fun a => rowMask a &&& colMask a
private def abMask := gather (faceList true) fun c => rowMask c.1 &&& colMask c.2.1

private def selectVertices (asRows : Bool) (p : Axis → Bool) :=
  gather indices fun a => if p a then (if asRows then rowMask a else colMask a) else 0

private theorem selected_row (p : Axis → Bool) (i j : Axis) (h : p i = true) :
    bit (selectVertices true p) i j = true := by
  apply gather_mem _ _ i (in_indices i)
  simp [h,row_bit]

private theorem selected_col (p : Axis → Bool) (i j : Axis) (h : p j = true) :
    bit (selectVertices false p) i j = true := by
  apply gather_mem _ _ j (in_indices j)
  simp [h,col_bit]

private def levels : List Int := [-2,-1,0,1]
private def zeroMask (k : Layer) := diagMask ||| gather levels fun t =>
  selectVertices true (fun a => decide (potential a k = t)) &&&
    ((abMask &&& selectVertices false (fun b => decide (potential b k ≤ t-1))) |||
      selectVertices false (fun b => decide (potential b k ≤ t-2)))

private theorem potential_level (i : Axis) (k : Layer) : potential i k ∈ levels := by
  simp only [potential,cost,levels,List.mem_cons,List.not_mem_nil,or_false]
  split <;> (repeat' split) <;> omega

private theorem zero_covered (i j : Axis) (k : Layer) (h : ¬0 < weight i j k) :
    bit (zeroMask k) i j = true := by
  unfold zeroMask; rw [bit_or,Bool.or_eq_true]
  by_cases diag : i = j
  · left; subst j
    apply gather_mem _ _ i (in_indices i)
    simp [bit_and,row_bit,col_bit]
  · right
    apply gather_mem _ _ (potential i k) (potential_level i k)
    rw [bit_and,Bool.and_eq_true]
    refine ⟨selected_row _ _ _ (by simp), ?_⟩
    rw [bit_or,Bool.or_eq_true]
    change ¬ 0 < cost i j - potential i k + potential j k at h
    change ¬ 0 < (if i = j then 0 else if (i,j) ∈
      (faceList true).map (fun c => (c.1,c.2.1)) then 1 else 2) -
      potential i k + potential j k at h
    rw [if_neg diag] at h
    split at h
    · rename_i hab
      obtain ⟨c,mem,eq⟩ := List.mem_map.mp hab
      left; rw [bit_and,Bool.and_eq_true]
      refine ⟨?_,selected_col _ _ _ (decide_eq_true (by omega))⟩
      apply gather_mem _ _ c mem
      simp only [bit_and,row_bit,col_bit]
      have a := congrArg Prod.fst eq
      have b := congrArg Prod.snd eq
      simp_all
    · right
      exact selected_col _ _ _ (decide_eq_true (by omega))

/-- Empty failure mask checks all 576 cells of one layer. -/
private def failures (k : Layer) : Mask :=
  let s := scan k (List.finRange 108)
  s.bad ||| ((s.seen ||| s.twice) &&& zeroMask k)


/-- A group is one sixth of the layers; each leaf checks all 576 cells. -/
private def checkedGroup (b : Fin 6) : Prop :=
  ∀ r : Fin 6, failures ⟨6*b.val+r.val, by omega⟩ = 0

section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

local macro "check_group" : tactic => `(tactic|
  (unfold checkedGroup
   simp only [Fin.forall_fin_succ]
   repeat' apply And.intro
   all_goals decide +kernel))

private theorem group0 : checkedGroup 0 := by check_group
private theorem group1 : checkedGroup 1 := by check_group
private theorem group2 : checkedGroup 2 := by check_group
private theorem group3 : checkedGroup 3 := by check_group
private theorem group4 : checkedGroup 4 := by check_group
private theorem group5 : checkedGroup 5 := by check_group

end

private theorem layers_checked : ∀ k : Layer, failures k = 0 := by
  have blocks : ∀ b : Fin 6, checkedGroup b := by
    simp only [Fin.forall_fin_succ]
    exact ⟨group0, group1, group2, group3, group4, group5,
      fun i => Fin.elim0 i⟩
  intro k
  let b : Fin 6 := ⟨k.val / 6, by omega⟩
  let r : Fin 6 := ⟨k.val % 6, by omega⟩
  have eq : (⟨6*b.val+r.val, by omega⟩ : Layer) = k :=
    Fin.ext (by dsimp [b,r]; omega)
  exact eq ▸ blocks b r

theorem residual_load : ResidualLoadBound := by
  intro i j k
  have good := congrArg (fun m => bit m i j) (layers_checked k)
  change bit (failures k) i j = bit 0 i j at good
  rw [show bit 0 i j = false from bit_zero i j] at good
  simp only [failures,bit_or,bit_and,Bool.or_eq_false_iff] at good
  have hs := scan_sum k i j (List.finRange 108) good.1
  change axisSum 108 (charge i j k) ≤ _
  rw [sum_as_list,hs]
  split
  · unfold digit
    split <;> split <;> decide
  · rename_i h
    have cov := zero_covered i j k h
    have empty := good.2
    rw [cov,Bool.and_true,Bool.or_eq_false_iff] at empty
    simp [empty.1,empty.2,digit]

end MinusOne.V014.Torus6
