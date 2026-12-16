import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Convex.Hull
import Mathlib.Data.Set.Card
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.Compactness.Compact

abbrev CTPoint := ℝ × ℝ

def ctDet (a b c : CTPoint) : ℝ :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

def ctArea {I : Type} (p : I → CTPoint) (S : Set I) : Set CTPoint :=
  convexHull ℝ (p '' S)

def ctMesh {I : Type} (p : I → CTPoint) (R : Set CTPoint) (T : Set (Set I)) : Prop :=
  Function.Injective p ∧
  (∀ S ∈ T, ∃ a b c, S = {a,b,c} ∧ ctDet (p a) (p b) (p c) ≠ 0) ∧
  (∀ i, ∃ S ∈ T, i ∈ S) ∧
  (∀ x, x ∈ R ↔ ∃ S ∈ T, x ∈ ctArea p S) ∧
  ∀ S ∈ T, ∀ U ∈ T, ctArea p S ∩ ctArea p U = ctArea p (S ∩ U)

def ctEdges {n : ℕ} : Set (Set (Fin n)) :=
  {S | ∃ i j : Fin n, (i.val + 1) % n = j.val ∧ S = {i,j}}

def ctPolygon {n : ℕ} (p : Fin n → CTPoint) (R : Set CTPoint) : Prop :=
  Function.Injective p ∧ IsCompact R ∧ (interior R).Nonempty ∧
  (∀ x, x ∈ frontier R ↔ ∃ E ∈ ctEdges, x ∈ ctArea p E) ∧
  ∀ E ∈ ctEdges, ∀ F ∈ ctEdges, ctArea p E ∩ ctArea p F = ctArea p (E ∩ F)

def ctFill {n : ℕ} (p q : Fin n → CTPoint) (R S : Set CTPoint) (k : ℕ) : Prop :=
  ∃ a b : Fin k → CTPoint,
    (∀ i, a i ∈ interior R ∧ b i ∈ interior S) ∧
    ∃ T, ctMesh (Sum.elim p a) R T ∧ ctMesh (Sum.elim q b) S T

def wishpool_target_prop : Prop :=
  (∃ C : ℕ, ∀ n : ℕ, 3 ≤ n → ∀ (p q : Fin n → CTPoint) (R S : Set CTPoint),
    ctPolygon p R → ctPolygon q S → ∃ k, k ≤ C * n^2 ∧ ctFill p q R S k) ∧
  (∃ D : ℕ, 0 < D ∧ ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 3 ≤ n ∧
    ∃ (p q : Fin n → CTPoint) (R S : Set CTPoint),
      ctPolygon p R ∧ ctPolygon q S ∧ ∀ k, ctFill p q R S k → n^2 ≤ D * k)