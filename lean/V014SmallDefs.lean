import V014Counterexample

namespace MinusOne.V014.Torus6
open MinusOne.V015

abbrev Family := Fin 3
abbrev Line := Fin 6

abbrev Vertex := Fin 6 × Fin 6
abbrev FaceCell := Cell 24 24 36

def color (v : Vertex) := (v.1.val + v.2.val) % 3
/-- Within a color, scanning by x then y gives two vertices per x. -/
def rank (v : Vertex) : Fin 12 := ⟨2*v.1.val + v.2.val/3, by omega⟩

def faceCell (upper : Bool) (s : Fin 36) : FaceCell :=
  let x : Fin 6 := ⟨s.val / 6, by omega⟩
  let y : Fin 6 := ⟨s.val % 6, by omega⟩
  let v : Vertex := (x,y)
  let next : Vertex := if upper then (x+1,y) else (x,y+1)
  let diag : Vertex := (x+1,y+1)
  let vertex := fun c => if color v = c then v else if color next = c then next else diag
  (⟨(rank (vertex 0)).val, by omega⟩,
   ⟨12 + (rank (vertex 1)).val, by omega⟩, ⟨(rank (vertex 2)).val, by omega⟩)

def faceList (upper : Bool) := (List.finRange 36).map (faceCell upper)
def faces := faceList true ++ faceList false

def endpoint (upper : Bool) : Table 24 24 36 := fun i j k =>
  if i = j ∨ k.val = 12 + i.val ∨ (i,j,k) ∈ faceList upper then 1 else 0

def flipped (x : Table 24 24 36) (c : FaceCell) : Bool :=
  if c ∈ faceList true then decide (atCell x c ≤ 0) else decide (1 ≤ atCell x c)

def size (x : Table 24 24 36) := faces.countP (flipped x)

def projJK (c : FaceCell) := (c.2.1, c.2.2)
def projIK (c : FaceCell) := (c.1, c.2.2)
def projIJ (c : FaceCell) := (c.1, c.2.1)

def cost (i j : Fin 24) : Int :=
  if i = j then 0 else if (i,j) ∈ (faceList true).map projIJ then 1 else 2

def potential (i : Fin 24) (k : Fin 36) : Int :=
  if original : k.val < 12 then
    if i.val < 12 then
      if (i,k) ∈ (faceList true).map projIK then 1 else 0
    else if (i,k) ∈ (faceList true).map projJK then 0 else 1
  else -cost ⟨k.val - 12, by omega⟩ i

def weight (i j : Fin 24) (k : Fin 36) := cost i j - potential i k + potential j k

abbrev Edge := Fin 108

def square (e : Edge) : Fin 36 := ⟨e.val / 3, by omega⟩

def upperCell (e : Edge) := faceCell true (square e)

/-- L in the same square, one square east, or one square south (modulo 6). -/
def lowerCell (e : Edge) : FaceCell :=
  let s := (square e).val
  let x := s / 6
  let y := s % 6
  let next := if e.val % 3 = 0 then s else if e.val % 3 = 1 then
    ((x+1) % 6)*6 + y else x*6 + (y+5) % 6
  faceCell false ⟨next, by have bound := (square e).isLt; dsimp [next, x, y, s]; split <;> (try split) <;> omega⟩

inductive TorusEdge where
  | ab (a b : Fin 24)
  | ac (a : Fin 24) (c : Fin 36)
  | bc (b : Fin 24) (c : Fin 36)
  deriving DecidableEq

def incidentKeys (c : FaceCell) : List TorusEdge :=
  [.ab c.1 c.2.1, .ac c.1 c.2.2, .bc c.2.1 c.2.2]

def edgeKey (e : Edge) : TorusEdge :=
  let u := upperCell e
  let l := lowerCell e
  if u.2.2 ≠ l.2.2 then .ab u.1 u.2.1
  else if u.2.1 ≠ l.2.1 then .ac u.1 u.2.2 else .bc u.2.1 u.2.2


def edgeForm (ij : Fin 24 → Fin 24 → Int)
    (ik jk : Fin 24 → Fin 36 → Int) : TorusEdge → Int
  | .ab a b =>
    let aux : Fin 36 := ⟨12+a.val, by omega⟩
    ij a b - jk b aux + ik b aux
  | .ac a k => ik a k - jk a k
  | .bc b k => jk b k - ik b k

def edgeValue (z : Table 24 24 36) (e : Edge) : Int :=
  edgeForm (fun i j => axisSum 36 (z i j))
    (fun i k => axisSum 24 fun j => z i j k)
    (fun j k => axisSum 24 fun i => z i j k) (edgeKey e)

def deltaPair (a : Fin n) (b : Fin m) (i : Fin n) (j : Fin m) : Int :=
  if i = a then (if j = b then 1 else 0) else 0

def edgeTerms (e : TorusEdge) :
    (Fin 24 → Fin 24 → Int) × (Fin 24 → Fin 36 → Int) × (Fin 24 → Fin 36 → Int) :=
  match e with
  | .ab a b =>
    let aux : Fin 36 := ⟨12+a.val, by omega⟩
    (deltaPair a b, fun i k => -deltaPair b aux i k, fun j k => -deltaPair b aux j k)
  | .ac a k => (fun _ _ => 0, fun i t => -deltaPair a k i t, fun j t => -deltaPair a k j t)
  | .bc b k => (fun _ _ => 0, deltaPair b k, deltaPair b k)

def edgeCoeff (e : Edge) (i j : Fin 24) (k : Fin 36) : Int :=
  let terms := edgeTerms (edgeKey e)
  terms.1 i j - terms.2.1 i k + terms.2.2 j k

def boundarySize (z : Table 24 24 36) : Int :=
  axisSum 108 fun e => cutEdge 1 (atCell z (upperCell e)) (atCell z (lowerCell e))

def ResidualLoadBound : Prop :=
  ∀ i j k, (axisSum 108 fun e => magnitude (edgeResidual edgeCoeff upperCell lowerCell e i j k)) ≤
    if 0 < weight i j k then 2 else 0

def CounterexampleAt6 : Prop :=
  ∃ x y : Table 24 24 36, Prefix.Nonnegative x ∧ Prefix.Nonnegative y ∧
    Prefix.SameMargins x y ∧ PositiveMargins x ∧ PositiveMargins y ∧
    ∀ ms, replay x ms = some y → ¬ PeakLE x ms 1

end MinusOne.V014.Torus6
