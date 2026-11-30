module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic

@[expose] public section

namespace EdgeDimensions

variable {V : Type*}

/-- Two presentations of the same unoriented edge. -/
def SameEdge (x y u v : V) : Prop := (x = u ∧ y = v) ∨ (x = v ∧ y = u)

def edgeScore (d : V → V → ℕ) (z x y : V) : ℕ := min (d z x) (d z y)

/-- On a nonempty colour class this is its minimum distance to the edge.
The empty case makes a total function. A partition below is surjective. -/
def blockScore [Fintype V] {k : ℕ} (d : V → V → ℕ) (c : V → Fin k)
    (i : Fin k) (x y : V) : ℕ :=
  let vals := (Finset.univ.filter fun z => c z = i).image fun z => edgeScore d z x y
  if h : vals.Nonempty then vals.min' h else 0

def PointsResolve (G : SimpleGraph V) (d : V → V → ℕ) (s : Finset V) : Prop :=
  ∀ x y u v, G.Adj x y → G.Adj u v →
    (∀ z ∈ s, edgeScore d z x y = edgeScore d z u v) → SameEdge x y u v

def ColorsResolve [Fintype V] (G : SimpleGraph V) (d : V → V → ℕ) {k : ℕ}
    (c : V → Fin k) : Prop :=
  ∀ x y u v, G.Adj x y → G.Adj u v →
    (∀ i, blockScore d c i x y = blockScore d c i u v) → SameEdge x y u v

def HasPoints (G : SimpleGraph V) (d : V → V → ℕ) (k : ℕ) : Prop :=
  ∃ s : Finset V, s.card = k ∧ PointsResolve G d s

def HasColors [Fintype V] (G : SimpleGraph V) (d : V → V → ℕ) (k : ℕ) : Prop :=
  ∃ c : V → Fin k, Function.Surjective c ∧ ColorsResolve G d c

set_option synthInstance.maxSize 4096 in
instance [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : V → V → ℕ) (s : Finset V) : Decidable (PointsResolve G d s) := by
  letI (x y u v : V) : Decidable (∀ z ∈ s, edgeScore d z x y = edgeScore d z u v) :=
    inferInstance
  unfold PointsResolve SameEdge
  infer_instance

instance [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : V → V → ℕ) (k : ℕ) (c : V → Fin k) : Decidable (ColorsResolve G d c) := by
  unfold ColorsResolve SameEdge
  infer_instance

instance [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : V → V → ℕ) (k : ℕ) : Decidable (HasPoints G d k) := by
  unfold HasPoints
  infer_instance

instance [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : V → V → ℕ) (k : ℕ) : Decidable (HasColors G d k) := by
  unfold HasColors Function.Surjective
  infer_instance

theorem least_size {P : ℕ → Prop} {n : ℕ} (exists_n : P n)
    (smaller : ∀ k : Fin n, ¬ P k.val) : sInf {k | P k} = n := by
  have mem : P (sInf {k | P k}) := Nat.sInf_mem ⟨n, exists_n⟩
  exact le_antisymm (Nat.sInf_le exists_n) (by
    by_contra! lt
    exact smaller ⟨_, lt⟩ mem)

noncomputable def edgeMetricDim (G : SimpleGraph V) : ℕ :=
  sInf {k | HasPoints G G.dist k}

noncomputable def edgePartitionDim [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf {k | HasColors G G.dist k}

/-- Finite cardinality of the usual neighbor set, with no choice of enumeration. -/
def DegreeAtMost (G : SimpleGraph V) (d : ℕ) : Prop :=
  ∀ v, Nat.card (G.neighborSet v) ≤ d

def IsChemGraph [Fintype V] (G : SimpleGraph V) : Prop :=
  G.Connected ∧ DegreeAtMost G 4

/-- Kuziak, Maritz, Vetrík and Yero, DML 12 (2023), Problem 3.1. -/
def Problem31 [Fintype V] (G : SimpleGraph V) : Prop :=
  edgePartitionDim G = 3 → 2 ≤ edgeMetricDim G ∧ edgeMetricDim G ≤ 3

/-- Two house graphs, joined by an edge between their roof vertices 4 and 9. -/
def houses : SimpleGraph (Fin 10) :=
  SimpleGraph.fromRel fun x y => (x, y) ∈
    ([(0,4), (1,5), (2,5), (1,6), (2,6), (0,7), (3,7), (0,8), (3,8),
       (4,8), (1,9), (4,9), (5,9)] : List (Fin 10 × Fin 10))

namespace Fork

inductive Vertex (q : ℕ) where
  | spine (pos : Fin (2*q+1))
  | stem (i : Fin q)
  | blue (i : Fin q)
  | red (i : Fin q)
  deriving DecidableEq, Fintype

inductive Edge (q : ℕ) where
  | spine (pos : Fin (2*q))
  | stem (i : Fin q)
  | blue (i : Fin q)
  | red (i : Fin q)
  deriving DecidableEq, Fintype

def anchor {q : ℕ} (i : Fin q) : Fin (2*q+1) := ⟨2*i.val+1, by omega⟩

def ends {q : ℕ} : Edge q → Vertex q × Vertex q
  | .spine j => (.spine j.castSucc, .spine j.succ)
  | .stem i  => (.spine (anchor i), .stem i)
  | .blue i  => (.stem i, .blue i)
  | .red i   => (.stem i, .red i)

/-- A spine of length 2q, with a stem and two leaves at each odd position. -/
def graph (q : ℕ) : SimpleGraph (Vertex q) :=
  SimpleGraph.fromRel fun x y => ∃ e : Edge q, ends e = (x, y)

end Fork
end EdgeDimensions
