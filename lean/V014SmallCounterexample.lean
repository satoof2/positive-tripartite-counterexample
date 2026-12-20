import V014SmallDefs

namespace MinusOne.V014.Torus6
open MinusOne.V015 MinusOne.MatrixRounding

private theorem sum_mono {f g : Fin n → Int} (h : ∀ i, f i ≤ g i) :
    axisSum n f ≤ axisSum n g := by
  induction n with
  | zero => exact Int.le_refl _
  | succ n ih => exact Int.add_le_add (ih (fun i => h i.castSucc)) (h (Fin.last n))

private theorem entry_le_sum {f : Fin n → Int} (h : ∀ i, 0 ≤ f i) (j : Fin n) :
    f j ≤ axisSum n f := by
  rw [← axisSum_ite_eq j (f j)]
  apply sum_mono
  intro i
  split <;> rename_i e
  · subst i; exact Int.le_refl _
  · exact h i

private theorem sum_nonneg {f : Fin n → Int} (h : ∀ i, 0 ≤ f i) : 0 ≤ axisSum n f := by
  simpa only [axisSum_zero] using sum_mono (f := fun _ => 0) h


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem faces_nodup : faces.Nodup := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem endpoint_sizes : size (endpoint true) = 0 ∧ size (endpoint false) = 72 := by decide +kernel

private theorem count_change {α : Type} [DecidableEq α] (p q : α → Bool)
    (xs support : List α) (unique : xs.Nodup) (agree : ∀ a ∈ xs, a ∉ support → p a = q a) :
    xs.countP p ≤ xs.countP q + support.length := by
  induction xs generalizing support with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp unique
    by_cases h : a ∈ support
    · have reduced := ih (support.erase a) tail (by
        intro t ht absent
        have ne : t ≠ a := fun he => fresh (he ▸ ht)
        exact agree t (List.mem_cons_of_mem _ ht) (by
          simpa [List.mem_erase_of_ne ne] using absent))
      have len := List.length_erase_of_mem h
      have pos := List.length_pos_of_mem h
      simp only [List.countP_cons]
      split <;> split <;> omega
    · have rest := ih support tail (fun t ht => agree t (List.mem_cons_of_mem _ ht))
      simp only [List.countP_cons, agree a (by simp) h]
      split <;> omega

private def moveCells (m : Move 24 24 36) : List FaceCell :=
  [(m.row.pos, m.col.pos, m.layer.pos),
   (m.row.pos, m.col.pos, m.layer.neg),
   (m.row.pos, m.col.neg, m.layer.pos),
   (m.row.pos, m.col.neg, m.layer.neg),
   (m.row.neg, m.col.pos, m.layer.pos),
   (m.row.neg, m.col.pos, m.layer.neg),
   (m.row.neg, m.col.neg, m.layer.pos),
   (m.row.neg, m.col.neg, m.layer.neg)]

theorem size_step (x : Table 24 24 36) (m : Move 24 24 36) :
    size (m.apply x) ≤ size x + 8 := by
  apply count_change _ _ _ (moveCells m) faces_nodup
  rintro ⟨i,j,k⟩ _ outside
  have entry : atCell (m.apply x) (i,j,k) = atCell x (i,j,k) := by
    simp [moveCells] at outside
    simp only [atCell, Move.apply, pulse]
    split <;> split <;> split <;> split <;> split <;> split <;>
      simp_all [Fin.ext_iff]
  simp only [flipped, entry]

theorem endpoint_nonnegative (b : Bool) : Prefix.Nonnegative (endpoint b) := by
  intro i j k
  unfold endpoint
  split <;> decide

theorem endpoint_positive (b : Bool) : PositiveMargins (endpoint b) := by
  have hn := endpoint_nonnegative b
  refine ⟨?_, ?_, ?_⟩
  · intro j k
    have h := entry_le_sum (fun i => hn i j k) j
    exact Int.lt_of_lt_of_le (by simp [endpoint]) h
  · intro i k
    have h := entry_le_sum (fun j => hn i j k) i
    exact Int.lt_of_lt_of_le (by simp [endpoint]) h
  · intro i j
    let aux : Fin 36 := ⟨12+i.val, by omega⟩
    have h := entry_le_sum (fun k => hn i j k) aux
    exact Int.lt_of_lt_of_le (by simp [endpoint, aux]) h

theorem crossing_of_replay {ms} (reach : replay (endpoint true) ms = some (endpoint false)) :
    ∃ t, t ≤ ms.length ∧ 32 ≤ size (stateAt (endpoint true) ms t) ∧
      size (stateAt (endpoint true) ms t) ≤ 39 := by
  have step (t) (ht : t < ms.length) :
      size (stateAt (endpoint true) ms (t+1)) ≤ size (stateAt (endpoint true) ms t) + 8 := by
    simpa only [stateAt, List.take_succ_eq_append_getElem ht, List.foldl_append,
      List.foldl_cons, List.foldl_nil] using size_step (stateAt (endpoint true) ms t) ms[t]
  have same := replay_prefix reach ms.length
  rw [List.take_length, reach] at same
  have last := Option.some.inj same
  obtain ⟨t, ht, _, hlo, hhi⟩ :=
    first_crossing (fun t => size (stateAt (endpoint true) ms t))
      (threshold := 32) (by simp [stateAt, endpoint_sizes.1])
      (by change 32 ≤ size (stateAt _ _ ms.length); rw [← last, endpoint_sizes.2]; decide) step
  exact ⟨t, ht, hlo, by omega⟩

#print axioms endpoint_positive
#print axioms endpoint_sizes
#print axioms size_step
#print axioms crossing_of_replay

private def shared (i j : Fin 24) (k : Fin 36) : Int :=
  if i = j ∨ k.val = 12 + i.val then 1 else 0

private theorem endpoint_split (b : Bool) (i j k) :
    endpoint b i j k = shared i j k + (if (i,j,k) ∈ faceList b then 1 else 0) := by
  have disjoint : ∀ c ∈ faceList b, c.1 ≠ c.2.1 ∧ c.2.2.val < 12 := by
    intro c hc
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp hc
    simp only [faceCell, ne_eq, Fin.ext_iff]
    constructor <;> omega
  by_cases mem : (i,j,k) ∈ faceList b
  · obtain ⟨ne, small⟩ := disjoint _ mem
    change k.val < 12 at small
    change i ≠ j at ne
    have aux : k.val ≠ 12+i.val := by omega
    simp [endpoint, shared, mem, ne, aux]
  · simp [endpoint, shared, mem]

/-- On a coordinate line the sum of a set indicator counts the projected list
    entries at that line. Uniqueness is needed before adding the indicators. -/
private theorem line_sum {β : Type} [DecidableEq β]
    (xs : List FaceCell) (unique : xs.Nodup) (line : Fin n → FaceCell) (project : FaceCell → β)
    (key : β) (coord : FaceCell → Fin n)
    (matchCell : ∀ i a, line i = a ↔ project a = key ∧ i = coord a) :
    (axisSum n fun i => if line i ∈ xs then 1 else 0) =
      ((xs.map project).countP (fun v => decide (v = key)) : Int) := by
  induction xs with
  | nil => simp [axisSum_zero]
  | cons a xs ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp unique
    have splitCell (i) : (if line i ∈ a :: xs then (1:Int) else 0) =
        (if line i = a then 1 else 0) + (if line i ∈ xs then 1 else 0) := by
      by_cases h : line i = a <;> simp [h, fresh]
    simp only [splitCell, axisSum_add, ih tail, List.map_cons, List.countP_cons]
    by_cases h : project a = key <;>
      simp [matchCell, h, axisSum_ite_eq, axisSum_zero, Int.add_comm]


private def projectedPerm {α : Type} (p : FaceCell → α) :=
  ((faceList true).map p).Perm ((faceList false).map p)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem projected_edges :
    projectedPerm projJK ∧ projectedPerm projIK ∧ projectedPerm projIJ := by
  unfold projectedPerm
  decide +kernel

private theorem unique_faces (b : Bool) : (faceList b).Nodup := by
  have h := List.pairwise_append.mp faces_nodup
  cases b
  · exact h.2.1
  · exact h.1

theorem endpoint_sameMargins : Prefix.SameMargins (endpoint true) (endpoint false) := by
  have jk (b : Bool) (j k) := line_sum (faceList b) (unique_faces b)
    (fun i => (i,j,k)) projJK (j,k) Prod.fst (by intro i a; rcases a with ⟨r,c,t⟩; simp only [projJK, Prod.mk.injEq, Fin.ext_iff]; omega)
  have ik (b : Bool) (i k) := line_sum (faceList b) (unique_faces b)
    (fun j => (i,j,k)) projIK (i,k) (fun c => c.2.1) (by
      intro j a; rcases a with ⟨r,c,t⟩; simp only [projIK, Prod.mk.injEq, Fin.ext_iff]; omega)
  have ij (b : Bool) (i j) := line_sum (faceList b) (unique_faces b)
    (fun k => (i,j,k)) projIJ (i,j) (fun c => c.2.2) (by
      intro k a; rcases a with ⟨r,c,t⟩; simp only [projIJ, Prod.mk.injEq, Fin.ext_iff]; omega)
  refine ⟨?_, ?_, ?_⟩
  · intro j k
    simp only [endpoint_split, axisSum_add]
    refine congrArg (fun v : Int => (axisSum _ fun i => shared i j k) + v) ?_
    exact (jk true j k).trans ((congrArg Int.ofNat (projected_edges.1.countP_eq (fun v => decide (v = (j,k))))).trans (jk false j k).symm)
  · intro i k
    simp only [endpoint_split, axisSum_add]
    refine congrArg (fun v : Int => (axisSum _ fun j => shared i j k) + v) ?_
    exact (ik true i k).trans ((congrArg Int.ofNat (projected_edges.2.1.countP_eq (fun v => decide (v = (i,k))))).trans (ik false i k).symm)
  · intro i j
    change (axisSum _ fun k => endpoint true i j k) = axisSum _ (fun k => endpoint false i j k)
    simp only [endpoint_split, axisSum_add]
    refine congrArg (fun v : Int => (axisSum _ fun k => shared i j k) + v) ?_
    exact (ij true i j).trans ((congrArg Int.ofNat (projected_edges.2.2.countP_eq (fun v => decide (v = (i,j))))).trans (ij false i j).symm)

theorem endpoint_reachable : ∃ ms, replay (endpoint true) ms = some (endpoint false) :=
  ⟨_, Connectivity.generate_replay (endpoint_nonnegative true) (endpoint_nonnegative false)
    endpoint_sameMargins⟩

#print axioms endpoint_reachable
#print axioms endpoint_sameMargins
end MinusOne.V014.Torus6
