import V014SmallDefs

namespace MinusOne.V014.Torus6

/-- Families use displacement pairs (east,zero), (south,zero), (east,south). -/
def position (f : Family) (l : Line) (t : Nat) : Fin 36 :=
  let x := if f.val = 1 then l.val else ((t+1)/2) % 6
  let y := if f.val = 0 then l.val else if f.val = 1 then
    (6 - ((t+1)/2) % 6) % 6 else (l.val + t/2) % 6
  ⟨6*x+y, by dsimp [x,y]; split <;> split <;> (try split) <;> omega⟩

def vertexAt (f : Family) (l : Line) (t : Nat) : FaceCell :=
  faceCell (decide (t % 2 = 0)) (position f l t)

/-- Odd steps are indexed at the next U face; even steps at the current U. -/
def edgeAt (f : Family) (l : Line) (t : Nat) : Edge :=
  let s := position f l (if t % 2 = 0 then t else t+1)
  let d := if t % 2 = 0 then (if f.val = 1 then 2 else 1)
    else (if f.val = 2 then 2 else 0)
  ⟨3*s.val+d, by dsimp [d]; split <;> split <;> omega⟩

def vertices (f : Family) (l : Line) := (List.range 12).map (vertexAt f l)
def edges (f : Family) (l : Line) := (List.range 12).map (edgeAt f l)

section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem partitions : ∀ f : Family,
    ((List.finRange 6).flatMap (vertices f)).Perm faces := by decide +kernel

theorem closed : ∀ (f : Family) (l : Line),
    vertexAt f l 12 = vertexAt f l 0 := by decide +kernel

theorem vertices_nodup : ∀ (f : Family) (l : Line),
    (vertices f l).Nodup := by decide +kernel

theorem vertices_length (f : Family) (l : Line) : (vertices f l).length = 12 := by
  simp [vertices]

theorem edges_nodup : ∀ (f : Family) (l : Line),
    (edges f l).Nodup := by decide +kernel

theorem edges_length (f : Family) (l : Line) : (edges f l).length = 12 := by
  simp [edges]

theorem adjacent : ∀ (f : Family) (l : Line) (s : Fin 12),
    let e := edgeAt f l s.val
    let a := vertexAt f l s.val
    let b := vertexAt f l (s.val+1)
    (a = upperCell e ∧ b = lowerCell e) ∨
      (a = lowerCell e ∧ b = upperCell e) := by decide +kernel

theorem edge_twice :
    ((List.finRange 3).flatMap fun f => (List.finRange 6).flatMap (edges f)).Perm
      ((List.finRange 108) ++ (List.finRange 108)) := by decide +kernel

theorem intersection_two : ∀ (f g : Family), f ≠ g → ∀ (a b : Line),
    ((vertices f a).filter fun c => decide (c ∈ vertices g b)).length = 2 := by
  decide +kernel

/-- Each intersection consists of one U face and one L face. -/
theorem intersection_by_side : ∀ (f g : Family), f ≠ g → ∀ (a b : Line) (side : Bool),
    ((vertices f a).filter fun c => decide (c ∈ vertices g b ∧ c ∈ faceList side)).length = 1 := by
  decide +kernel

end

#print axioms partitions
#print axioms closed
#print axioms vertices_nodup
#print axioms edges_nodup
#print axioms adjacent
#print axioms edge_twice
#print axioms intersection_two
#print axioms intersection_by_side

end MinusOne.V014.Torus6
