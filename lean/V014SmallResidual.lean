import V014SmallCounterexample

namespace MinusOne.V014.Torus6
open MinusOne.V015 MinusOne.MatrixRounding

private theorem weight_diag (i k) : weight i i k = 0 := by simp [weight, cost]; omega

private theorem weight_aux_row (i j : Fin 24) (k : Fin 36) (hk : k.val = 12+i.val) :
    weight i j k = 0 := by
  have late : ¬ k.val < 12 := by omega
  have eq : (⟨k.val - 12, by omega⟩ : Fin 24) = i := Fin.ext (by change k.val - 12 = i.val; omega)
  simp only [weight, potential, dif_neg late, eq]
  have zero : cost i i = 0 := by simp [cost]
  rw [zero]
  omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem weight_faces : faces.all (fun c => decide (atCell weight c = 0)) = true := by
  decide +kernel

theorem endpoint_balance (b : Bool) : pairing weight (endpoint b) = 0 := by
  have entries (i j k) : weight i j k * endpoint b i j k = 0 := by
    unfold endpoint
    split
    · rename_i occupied
      rcases occupied with diag | aux | face
      · subst j; simp [weight_diag]
      · simp [weight_aux_row i j k aux]
      · have mem : (i,j,k) ∈ faces := by
          cases b <;> simp_all [faces]
        have h := List.all_eq_true.mp weight_faces _ mem
        simpa [atCell] using h
    · simp
  simp only [pairing, cellSum, entries, axisSum_zero]

private theorem prefix_balance {z : Table 24 24 36} (b : Bool)
    (hm : Prefix.SameMargins z (endpoint b)) : pairing weight z = 0 :=
  (weighted_sum_of_sameMargins hm cost potential potential).trans (endpoint_balance b)


private theorem cost_range (i j) : 0 ≤ cost i j ∧ cost i j ≤ 2 := by
  unfold cost
  split
  · decide
  · split <;> decide

private theorem cost_pos (i j) (h : i ≠ j) : 1 ≤ cost i j := by
  simp only [cost, if_neg h]
  split <;> decide

private theorem original_range (i : Fin 24) (k : Fin 36) (h : k.val < 12) :
    0 ≤ potential i k ∧ potential i k ≤ 1 := by
  simp only [potential, dif_pos h]
  split <;> split <;> decide

theorem weight_range (i j k) : 0 ≤ weight i j k ∧ weight i j k ≤ 4 := by
  by_cases diag : i = j
  · subst j; simp [weight_diag]
  have cij := cost_range i j
  have pos := cost_pos i j diag
  by_cases original : k.val < 12
  · have := original_range i k original
    have := original_range j k original
    unfold weight
    omega
  · let d : Fin 24 := ⟨k.val - 12, by omega⟩
    by_cases source : d = i
    · have eq := congrArg Fin.val source
      change k.val - 12 = i.val at eq
      rw [weight_aux_row i j k (by omega)]
      decide
    · have := cost_range d i
      have := cost_range d j
      have := cost_pos d i source
      simp only [weight, potential, dif_neg original]
      change 0 ≤ cost i j - (-cost d i) + (-cost d j) ∧
        cost i j - (-cost d i) + (-cost d j) ≤ 4
      omega

private theorem concrete_leakage {z : Table 24 24 36} (hm : Prefix.SameMargins z (endpoint true)) :
    cellSum (fun i j k => if 0 < weight i j k then magnitude (z i j k) else 0) ≤
      5 * (deficit z : Int) :=
  leakage_bound z weight weight_range (prefix_balance true hm)


private theorem stateAt_margins (x : Table I J K) (ms : List (Move I J K)) (t : Nat) :
    Prefix.SameMargins (stateAt x ms t) x := by
  induction ms generalizing x t with
  | nil => simp [stateAt, Prefix.SameMargins]
  | cons m ms ih =>
    cases t with
    | zero => exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
    | succ t =>
      have a := ih (m.apply x) t
      have b := margins m x
      exact ⟨fun j k => (a.1 j k).trans (b.1 j k),
        fun i k => (a.2.1 i k).trans (b.2.1 i k),
        fun i j => (a.2.2 i j).trans (b.2.2 i j)⟩

private theorem leakage_at_prefix (ms : List (Move 24 24 36)) (t : Nat) :
    let z := stateAt (endpoint true) ms t
    cellSum (fun i j k => if 0 < weight i j k then magnitude (z i j k) else 0) ≤
      5 * (deficit z : Int) :=
  concrete_leakage (stateAt_margins _ ms t)

private def checkedRow (p : Edge → Bool) (row : Fin 6) : Bool :=
  (List.finRange 18).all fun r => p ⟨18 * row.val + r.val, by omega⟩

private theorem from_rows {p : Edge → Bool} (h : ∀ row, checkedRow p row = true) (e : Edge) :
    p e = true := by
  let row : Fin 6 := ⟨e.val / 18, by omega⟩
  let r : Fin 18 := ⟨e.val % 18, by omega⟩
  have mem : r ∈ List.finRange 18 := by
    have idx : r.val < (List.finRange 18).length := by simp
    simpa using List.getElem_mem (l := List.finRange 18) idx
  have res := List.all_eq_true.mp (h row) r mem
  have eq : (⟨18 * row.val + r.val, by omega⟩ : Edge) = e := Fin.ext (by dsimp [row,r]; omega)
  simpa only [eq] using res

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem edge_incidence :
    ((List.finRange 108).map edgeKey).Nodup ∧
    ∀ e, edgeKey e ∈ incidentKeys (upperCell e) ∧ edgeKey e ∈ incidentKeys (lowerCell e) := by
  constructor
  · decide +kernel
  · intro e
    apply of_decide_eq_true
    apply from_rows (p := fun t => decide (edgeKey t ∈ incidentKeys (upperCell t) ∧
      edgeKey t ∈ incidentKeys (lowerCell t))) _ e
    simp only [Fin.forall_fin_succ]
    repeat' apply And.intro
    all_goals decide +kernel

private theorem edgeValue_eq {x y : Table 24 24 36} (h : Prefix.SameMargins x y) (e : Edge) :
    edgeValue x e = edgeValue y e := by
  unfold edgeValue
  cases edgeKey e <;> simp only [edgeForm, h.1, h.2.1, h.2.2]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem edgeValue_start (e : Edge) : edgeValue (endpoint true) e = 1 := by
  apply of_decide_eq_true
  apply from_rows (p := fun t => decide (edgeValue (endpoint true) t = 1)) _ e
  simp only [Fin.forall_fin_succ]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem swap_axes (f : Fin n → Fin m → Int) :
    (axisSum n fun i => axisSum m (f i)) = axisSum m (fun j => axisSum n fun i => f i j) := by
  induction n with
  | zero => simp [axisSum, axisSum_zero]
  | succ n ih =>
    simp only [axisSum, axisSum_add]
    rw [ih]

private theorem expand_weight (x : Table I J K) (f : Fin I → Fin J → Int)
    (p : Fin I → Fin K → Int) (q : Fin J → Fin K → Int) :
    cellSum (fun i j k => (f i j - p i k + q j k) * x i j k) =
      (axisSum I fun i => axisSum J fun j => f i j * axisSum K (x i j)) -
      (axisSum I fun i => axisSum K fun k => p i k * axisSum J fun j => x i j k) +
      (axisSum J fun j => axisSum K fun k => q j k * axisSum I fun i => x i j k) := by
  have row (i : Fin I) :
      (axisSum J fun j => axisSum K fun k => p i k * x i j k) =
        axisSum K (fun k => p i k * axisSum J fun j => x i j k) := by
    rw [swap_axes (fun j k => p i k * x i j k)]
    simp only [axisSum_mul_left]
  have col :
      (axisSum I fun i => axisSum J fun j => axisSum K fun k => q j k * x i j k) =
      axisSum J (fun j => axisSum K fun k => q j k * axisSum I fun i => x i j k) := by
    rw [swap_axes (fun i j => axisSum K fun k => q j k * x i j k)]
    apply congrArg (axisSum J)
    funext j
    rw [swap_axes (fun i k => q j k * x i j k)]
    simp only [axisSum_mul_left]
  simp only [cellSum, Int.add_mul, Int.sub_mul, axisSum_add, axisSum_sub,
    axisSum_mul_left, row, col]

theorem edgeValue_at_prefix (ms : List (Move 24 24 36)) (t : Nat) (e : Edge) :
    edgeValue (stateAt (endpoint true) ms t) e = 1 :=
  (edgeValue_eq (stateAt_margins _ ms t) e).trans (edgeValue_start e)

private theorem select_pair (a : Fin n) (b : Fin m) (v : Fin n → Fin m → Int) :
    (axisSum n fun i => axisSum m fun j => deltaPair a b i j * v i j) = v a b := by
  have inside (i) : (axisSum m fun j => deltaPair a b i j * v i j) =
      if i = a then v a b else 0 := by
    by_cases hi : i = a
    · subst i
      have entry (j) : deltaPair a b a j * v a j = if j = b then v a b else 0 := by
        by_cases hj : j = b <;> simp [deltaPair, hj]
      simp [entry, axisSum_ite_eq]
    · simp [deltaPair, hi, axisSum_zero]
  simp only [inside, axisSum_ite_eq]

private theorem select_neg_pair (a : Fin n) (b : Fin m) (v : Fin n → Fin m → Int) :
    (axisSum n fun i => axisSum m fun j => -deltaPair a b i j * v i j) = -v a b := by
  have h := select_pair a b v
  have entry (i j) : -deltaPair a b i j * v i j =
      (-1) * (deltaPair a b i j * v i j) := by simp [Int.neg_mul]
  simp only [entry, axisSum_mul_left, h]
  simp

theorem pairing_edgeCoeff (z : Table 24 24 36) (e : Edge) :
    pairing (edgeCoeff e) z = edgeValue z e := by
  unfold pairing edgeCoeff edgeValue
  rw [expand_weight]
  cases edgeKey e <;>
    simp only [edgeTerms, edgeForm, select_pair, select_neg_pair, Int.zero_mul, axisSum_zero] <;>
    omega

theorem boundary_at_prefix (load : ResidualLoadBound) (ms : List (Move 24 24 36)) (t : Nat) :
    boundarySize (stateAt (endpoint true) ms t) ≤ 10 * (deficit (stateAt (endpoint true) ms t) : Int) := by
  apply boundary_bound _ weight edgeCoeff upperCell lowerCell 1 weight_range
    (prefix_balance true (stateAt_margins _ ms t)) _ load
  intro e
  rw [pairing_edgeCoeff, edgeValue_at_prefix]

end MinusOne.V014.Torus6
