module

import Defs
meta import Defs
import Mathlib.Tactic

namespace EdgeDimensions.Sanity

set_option maxRecDepth 40000
set_option maxHeartbeats 8000000

variable {V : Type*} [Fintype V] [DecidableEq V]

private def shortDistances (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) : ℕ :=
  if u = v then 0 else if G.Adj u v then 1 else 2

omit [Fintype V] in
private theorem short_correct (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : ∀ x y, x ≠ y → ¬ G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj z y) :
    G.dist = shortDistances G := by
  funext x y
  by_cases e : x = y
  · subst y
    simp [shortDistances]
  by_cases a : G.Adj x y
  · simp [shortDistances, e, a, SimpleGraph.dist_eq_one_iff_adj]
  obtain ⟨z, xz, zy⟩ := h x y e a
  have hi : G.dist x y ≤ 2 := by
    simpa using SimpleGraph.dist_le (SimpleGraph.Walk.cons xz (.cons zy .nil))
  have lo := (xz.reachable.trans zy.reachable).one_lt_dist_of_ne_of_not_adj e a
  simp [shortDistances, e, a]
  omega

private theorem check_dims (G : SimpleGraph V) [DecidableRel G.Adj] (a b : ℕ)
    (two : ∀ x y, x ≠ y → ¬ G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj z y)
    (p : HasPoints G (shortDistances G) a)
    (pl : ∀ k : Fin a, ¬ HasPoints G (shortDistances G) k.val)
    (c : HasColors G (shortDistances G) b)
    (cl : ∀ k : Fin b, ¬ HasColors G (shortDistances G) k.val) :
    edgeMetricDim G = a ∧ edgePartitionDim G = b := by
  rw [edgeMetricDim, edgePartitionDim, short_correct G two]
  exact ⟨least_size p pl, least_size c cl⟩

private abbrev path3 := SimpleGraph.pathGraph 3
private abbrev triangle := (⊤ : SimpleGraph (Fin 3))
private abbrev star3 := SimpleGraph.fromRel fun x (_ : Fin 4) => x = 0
private abbrev tetrahedron := (⊤ : SimpleGraph (Fin 4))

-- Coordinates are distances to vertices for edim and to vertex blocks for epd.
private theorem path_dims : edgeMetricDim path3 = 1 ∧ edgePartitionDim path3 = 2 := by
  apply check_dims <;> decide +kernel

private theorem triangle_dims : edgeMetricDim triangle = 2 ∧ edgePartitionDim triangle = 3 := by
  apply check_dims <;> decide +kernel

private theorem star_dims : edgeMetricDim star3 = 2 ∧ edgePartitionDim star3 = 3 := by
  apply check_dims <;> decide +kernel

private theorem tetrahedron_dims : edgeMetricDim tetrahedron = 3 ∧ edgePartitionDim tetrahedron = 4 := by
  apply check_dims <;> decide +kernel

example : edgePartitionDim triangle = 3 ∧ Problem31 triangle := by
  exact ⟨triangle_dims.2, fun _ => by rw [triangle_dims.1]; decide⟩

example : edgePartitionDim path3 ≠ 3 ∧ edgePartitionDim tetrahedron ≠ 3 := by
  rw [path_dims.2, tetrahedron_dims.2]
  decide

example : IsChemGraph triangle := by
  refine ⟨SimpleGraph.connected_top, fun v => ?_⟩
  rw [Nat.card_eq_fintype_card]
  exact (Fintype.card_subtype_le _).trans (by decide)

example : ¬ DegreeAtMost (⊤ : SimpleGraph (Fin 6)) 4 := by
  intro h
  have bad := h 0
  rw [Nat.card_eq_fintype_card] at bad
  exact (by decide +kernel :
    ¬ Fintype.card ((⊤ : SimpleGraph (Fin 6)).neighborSet 0) ≤ 4) bad

end EdgeDimensions.Sanity
