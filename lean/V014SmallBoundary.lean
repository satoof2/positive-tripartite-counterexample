import V014SmallCycles
import V014SmallCounterexample

namespace MinusOne.V014.Torus6

def mixed (p : α → Bool) (xs : List α) : Bool :=
  xs.any p && xs.any (fun a => !(p a))

private def dist (a b : Bool) : Nat := if a = b then 0 else 1

private theorem triangle (a b c : Bool) : dist a c ≤ dist a b + dist b c := by
  cases a <;> cases b <;> cases c <;> decide

private def changes (f : Nat → Bool) (n : Nat) :=
  (List.range n).countP (fun t => decide (f t ≠ f (t+1)))

private theorem changes_succ (f : Nat → Bool) (n : Nat) :
    changes f (n+1) = changes f n + dist (f n) (f (n+1)) := by
  simp only [changes, List.range_succ, List.countP_append, List.countP_cons, List.countP_nil]
  by_cases h : f n = f (n+1) <;> simp [dist,h]

private theorem walk_dist (f : Nat → Bool) (n) : dist (f 0) (f n) ≤ changes f n := by
  induction n with
  | zero => simp [dist,changes]
  | succ n ih =>
    rw [changes_succ]
    have := triangle (f 0) (f n) (f (n+1))
    omega

private theorem via (f : Nat → Bool) (n t : Nat) (ht : t ≤ n) :
    dist (f 0) (f t) + dist (f t) (f n) ≤ changes f n := by
  induction n with
  | zero =>
    have eq : t = 0 := by omega
    subst t; simp [dist,changes]
  | succ n ih =>
    by_cases last : t = n+1
    · subst t; simpa [dist] using walk_dist f (n+1)
    · have prev := ih (by omega)
      have tri := triangle (f t) (f n) (f (n+1))
      rw [changes_succ]; omega

private theorem mixed_cycle (p : FaceCell → Bool) (v l)
    (hm : mixed p (vertices v l) = true) :
    2 ≤ changes (fun t => p (vertexAt v l t)) 12 := by
  let f t := p (vertexAt v l t)
  have opposite : ∃ t, t < 12 ∧ f t ≠ f 0 := by
    obtain ⟨pos,neg⟩ := Bool.and_eq_true_iff.mp hm
    cases h : f 0 with
    | false =>
      obtain ⟨c,hc,hp⟩ := List.any_eq_true.mp pos
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hc
      exact ⟨t,List.mem_range.mp ht, Bool.ne_false_iff.mpr hp⟩
    | true =>
      obtain ⟨c,hc,hp⟩ := List.any_eq_true.mp neg
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hc
      exact ⟨t,List.mem_range.mp ht, by change p _ ≠ _; simpa [h] using hp⟩
  obtain ⟨t,ht,ne⟩ := opposite
  have back : f 12 = f 0 := congrArg p (closed v l)
  have d := via f 12 t (by omega)
  simpa [back,dist,ne,Ne.symm ne] using d

def edgeBit (p : FaceCell → Bool) (e : Edge) :=
  decide (p (upperCell e) ≠ p (lowerCell e))

private theorem line_cut (p : FaceCell → Bool) (v l) :
    (edges v l).countP (edgeBit p) = changes (fun t => p (vertexAt v l t)) 12 := by
  rw [edges,List.countP_map]
  apply List.countP_congr
  intro t ht
  have h := adjacent v l ⟨t,List.mem_range.mp ht⟩
  change decide (p (upperCell _) ≠ p (lowerCell _)) = true ↔
    decide (p (vertexAt v l t) ≠ p (vertexAt v l (t+1))) = true
  rcases h with ⟨a,b⟩ | ⟨a,b⟩ <;> simp [a,b,ne_comm]

private theorem mixed_cost (p : FaceCell → Bool) (v) (ls : List Line) :
    2 * ls.countP (fun l => mixed p (vertices v l)) ≤
      (ls.flatMap (edges v)).countP (edgeBit p) := by
  induction ls with
  | nil => simp
  | cons l ls ih =>
    simp only [List.countP_cons, List.flatMap_cons, List.countP_append]
    split
    · rename_i hm
      have := mixed_cycle p v l hm
      rw [← line_cut] at this; omega
    · omega


def h (p : FaceCell → Bool) (f : Family) : Nat :=
  (List.finRange 6).countP (fun l => mixed p (vertices f l))
def cutCount (p : FaceCell → Bool) : Nat := (List.finRange 108).countP (edgeBit p)

theorem mixed_budget (p : FaceCell → Bool) : h p 0 + h p 1 + h p 2 ≤ cutCount p := by
  have a := mixed_cost p 0 (List.finRange 6)
  have b := mixed_cost p 1 (List.finRange 6)
  have c := mixed_cost p 2 (List.finRange 6)
  have eq := edge_twice.countP_eq (edgeBit p)
  rw [List.countP_append] at eq
  change _ = cutCount p + cutCount p at eq
  change ((List.finRange 6).flatMap (edges 0) ++
    ((List.finRange 6).flatMap (edges 1) ++
    ((List.finRange 6).flatMap (edges 2) ++ []))).countP (edgeBit p) = _ at eq
  simp only [List.countP_append, List.countP_nil] at eq
  unfold h
  omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem product_sum : ∀ a b c : Fin 7,
    16 ≤ a.val*b.val → 16 ≤ a.val*c.val → 16 ≤ b.val*c.val →
    12 ≤ a.val+b.val+c.val := by decide +kernel


private theorem no_pure_mixed (p : FaceCell → Bool) (f : Family) (l : Line)
    (noPure : ¬ ∀ c ∈ vertices f l, p c = true)
    (c : FaceCell) (hc : c ∈ vertices f l) (pc : p c = true) :
    mixed p (vertices f l) = true := by
  have neg : (vertices f l).any (fun a => !(p a)) = true := by
    apply Bool.ne_false_iff.mp
    intro hn
    apply noPure
    intro a ha
    cases hp : p a with
    | true => rfl
    | false =>
      have ht : (vertices f l).any (fun a => !(p a)) = true :=
        List.any_eq_true.mpr ⟨a, ha, by simp [hp]⟩
      rw [hn] at ht
      contradiction
  exact Bool.and_eq_true_iff.mpr ⟨List.any_eq_true.mpr ⟨c,hc,pc⟩,neg⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem filter_faces : ∀ (f : Family) (l : Line),
    (faces.filter fun c => decide (c ∈ vertices f l)).Perm (vertices f l) := by
  decide +kernel

private theorem line_area (p : FaceCell → Bool) (f g : Family) (fg : f ≠ g)
    (a : Line) (noPure : ∀ l, ¬ ∀ c ∈ vertices g l, p c = true) :
    (vertices f a).countP p ≤ 2 * h p g := by
  let q := fun c => decide (c ∈ vertices f a) && p c
  have eq : faces.countP q = (vertices f a).countP p := by
    have e := (filter_faces f a).countP_eq p
    simpa only [List.countP_filter, q, Bool.and_comm] using e
  have bound (ls : List Line) : (ls.flatMap (vertices g)).countP q ≤
      2 * ls.countP (fun l => mixed p (vertices g l)) := by
    induction ls with
    | nil => simp
    | cons l ls ih =>
      simp only [List.flatMap_cons, List.countP_append, List.countP_cons]
      by_cases hm : mixed p (vertices g l) = true
      · have le : (vertices g l).countP q ≤ 2 := by
          have mono := List.countP_mono_left (l := vertices g l)
            (p := q) (q := fun c => decide (c ∈ vertices f a))
            (fun c hc hp => (Bool.and_eq_true_iff.mp hp).1)
          have eq2 := intersection_two g f (Ne.symm fg) l a
          rw [← List.countP_eq_length_filter] at eq2
          omega
        simp only [hm, ite_true]
        omega
      · have zero : (vertices g l).countP q = 0 := by
          apply List.countP_eq_zero.mpr
          intro c hc hp
          exact hm (no_pure_mixed p g l (noPure l) c hc (Bool.and_eq_true_iff.mp hp).2)
        simp [hm, zero]
        omega
  have le := bound (List.finRange 6)
  rw [(partitions g).countP_eq q, eq] at le
  exact le

private theorem area_product (p : FaceCell → Bool) (f g : Family) (fg : f ≠ g)
    (noPure : ∀ f l, ¬ ∀ c ∈ vertices f l, p c = true) :
    faces.countP p ≤ 2 * h p f * h p g := by
  have bound (ls : List Line) : (ls.flatMap (vertices f)).countP p ≤
      (2 * h p g) * ls.countP (fun l => mixed p (vertices f l)) := by
    induction ls with
    | nil => simp
    | cons l ls ih =>
      simp only [List.flatMap_cons, List.countP_append, List.countP_cons]
      by_cases hm : mixed p (vertices f l) = true
      · have le := line_area p f g fg l (noPure g)
        simp only [hm, ite_true, Nat.mul_add, Nat.mul_one]
        omega
      · have zero : (vertices f l).countP p = 0 := by
          apply List.countP_eq_zero.mpr
          intro c hc hp
          exact hm (no_pure_mixed p f l (noPure f l) c hc hp)
        simp only [hm, Bool.false_eq_true, ite_false, Nat.add_zero, zero, Nat.zero_add]
        exact ih
  have le := bound (List.finRange 6)
  rw [(partitions f).countP_eq p] at le
  simpa [h, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using le


private theorem shared_vertex (f g : Family) (fg : f ≠ g) (a b : Line) :
    ∃ c, c ∈ vertices f a ∧ c ∈ vertices g b := by
  have eq := intersection_two f g fg a b
  obtain ⟨c,hc⟩ := List.exists_mem_of_length_pos (by omega :
    0 < ((vertices f a).filter fun c => decide (c ∈ vertices g b)).length)
  have hc := List.mem_filter.mp hc
  exact ⟨c,hc.1,of_decide_eq_true hc.2⟩

private theorem pure_both (p : FaceCell → Bool)
    (fi fo : Family) (a b : Line)
    (inside : ∀ c ∈ vertices fi a, p c = true)
    (outside : ∀ c ∈ vertices fo b, (!p c) = true) :
    12 ≤ h p 0 + h p 1 + h p 2 := by
  have same : fi = fo := by
    apply Classical.byContradiction
    intro ne
    obtain ⟨c,ci,co⟩ := shared_vertex fi fo ne a b
    have x := inside c ci
    have y := outside c co
    simp [x] at y
  subst fo
  have full (g : Family) (hg : g ≠ fi) : h p g = 6 := by
    have every (l : Line) : mixed p (vertices g l) = true := by
      obtain ⟨c,ci,cg⟩ := shared_vertex fi g (Ne.symm hg) a l
      obtain ⟨d,do_,dg⟩ := shared_vertex fi g (Ne.symm hg) b l
      exact Bool.and_eq_true_iff.mpr ⟨List.any_eq_true.mpr ⟨c,cg,inside c ci⟩,
        List.any_eq_true.mpr ⟨d,dg,outside d do_⟩⟩
    exact (List.countP_eq_length.mpr (fun l _ => every l))
  have cases : fi = 0 ∨ fi = 1 ∨ fi = 2 := by
    have all : ∀ f : Family, f = 0 ∨ f = 1 ∨ f = 2 := by decide
    exact all fi
  rcases cases with rfl | rfl | rfl
  · have := full 1 (by decide); have := full 2 (by decide); omega
  · have := full 0 (by decide); have := full 2 (by decide); omega
  · have := full 0 (by decide); have := full 1 (by decide); omega

private theorem no_pure_sum (p : FaceCell → Bool) (area : 32 ≤ faces.countP p)
    (none : ∀ f l, ¬ ∀ c ∈ vertices f l, p c = true) :
    12 ≤ h p 0 + h p 1 + h p 2 := by
  have bound (f : Family) : h p f < 7 := by
    have := List.countP_le_length (p := fun l => mixed p (vertices f l)) (l := List.finRange 6)
    simpa [h] using (show (List.finRange 6).countP (fun l => mixed p (vertices f l)) < 7 by
      simpa using Nat.lt_succ_of_le this)
  have ab := area_product p 0 1 (by decide) none
  have ac := area_product p 0 2 (by decide) none
  have bc := area_product p 1 2 (by decide) none
  apply product_sum ⟨h p 0,bound 0⟩ ⟨h p 1,bound 1⟩ ⟨h p 2,bound 2⟩
  · change 16 ≤ h p 0 * h p 1; rw [Nat.mul_assoc] at ab; omega
  · change 16 ≤ h p 0 * h p 2; rw [Nat.mul_assoc] at ac; omega
  · change 16 ≤ h p 1 * h p 2; rw [Nat.mul_assoc] at bc; omega

theorem abstract_cut (p : FaceCell → Bool)
    (lo : 32 ≤ faces.countP p) (hi : faces.countP p ≤ 39) : 12 ≤ cutCount p := by
  have budget := mixed_budget p
  have sum : 12 ≤ h p 0 + h p 1 + h p 2 := by
    by_cases inside : ∃ f l, ∀ c ∈ vertices f l, p c = true
    · by_cases outside : ∃ f l, ∀ c ∈ vertices f l, (!p c) = true
      · obtain ⟨fi,a,ha⟩ := inside
        obtain ⟨fo,b,hb⟩ := outside
        exact pure_both p fi fo a b ha hb
      · let q := fun c => !(p c)
        have total : faces.length = 72 := by simp [faces,faceList]
        have split := List.length_eq_countP_add_countP p (l := faces)
        have area : 32 ≤ faces.countP q := by
          simpa [q] using (show 32 ≤ faces.countP (fun c => ¬ p c) by omega)
        have none : ∀ f l, ¬ ∀ c ∈ vertices f l, q c = true :=
          fun f l hp => outside ⟨f,l,hp⟩
        have result := no_pure_sum q area none
        have comp (f : Family) : h q f = h p f := by
          simp [h, mixed, q, Bool.and_comm]
        simpa only [comp] using result
    · exact no_pure_sum p lo (fun f l hp => inside ⟨f,l,hp⟩)
  omega

private theorem face_mem (b : Bool) (i : Fin 36) : faceCell b i ∈ faceList b := by
  apply List.mem_map.mpr
  refine ⟨i, ?_, rfl⟩
  have idx : i.val < (List.finRange 36).length := by simp
  simpa using List.getElem_mem (l := List.finRange 36) idx

private theorem bit_indicator (z : Table 24 24 36) (e : Edge) :
    cutEdge 1 (atCell z (upperCell e)) (atCell z (lowerCell e)) =
      if edgeBit (flipped z) e then 1 else 0 := by
  have up : upperCell e ∈ faceList true := face_mem true _
  have low : lowerCell e ∈ faceList false := face_mem false _
  have disj := (List.pairwise_append.mp faces_nodup).2.2
  have excl : lowerCell e ∉ faceList true := fun h => (disj _ h _ low) rfl
  simp only [edgeBit, flipped, if_pos up, if_neg excl, cutEdge]
  by_cases a : atCell z (upperCell e) ≤ 0 <;> by_cases b : 1 ≤ atCell z (lowerCell e) <;>
    simp [a,b]

private theorem axis_count (p : Fin n → Bool) :
    (axisSum n fun i => if p i then 1 else 0) = ((List.finRange n).countP p : Int) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.finRange_succ_last]
    simp only [axisSum, List.countP_append, List.countP_map, List.countP_cons, List.countP_nil,
      Int.natCast_add]
    have rec := ih (fun i => p i.castSucc)
    cases h : p (Fin.last n) <;> simp [h,Function.comp_def] at * <;> omega

theorem torus_boundary_lower (z : Table 24 24 36) (lo : 32 ≤ size z) (hi : size z ≤ 39) :
    12 ≤ boundarySize z := by
  have h := abstract_cut (flipped z) lo hi
  unfold cutCount at h
  unfold boundarySize
  simp only [bit_indicator, axis_count]
  omega


#print axioms mixed_budget
#print axioms product_sum
#print axioms abstract_cut
#print axioms torus_boundary_lower

end MinusOne.V014.Torus6
