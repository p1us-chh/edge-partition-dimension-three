module

public import Defs

@[expose] public section

namespace EdgeDimensions

/-- The two dimensions and the graph class of the order-ten witness. -/
def HouseTarget : Prop :=
  IsChemGraph houses ∧ DegreeAtMost houses 3 ∧
    edgePartitionDim houses = 3 ∧ edgeMetricDim houses = 4

/-- An exact realization at every parameter, including order and tree structure. -/
def FamilyTarget : Prop :=
  ∀ q : ℕ, 2 ≤ q →
    (Fork.graph q).IsTree ∧ DegreeAtMost (Fork.graph q) 3 ∧
    Fintype.card (Fork.Vertex q) = 5*q+1 ∧
    edgePartitionDim (Fork.graph q) = 3 ∧ edgeMetricDim (Fork.graph q) = q

def RefutationTarget : Prop :=
  ∃ (n : ℕ) (G : SimpleGraph (Fin n)), IsChemGraph G ∧ ¬ Problem31 G

def UnboundedTarget : Prop :=
  ∀ bound : ℕ, ∃ q : ℕ, (Fork.graph q).IsTree ∧ IsChemGraph (Fork.graph q) ∧
    edgePartitionDim (Fork.graph q) = 3 ∧ bound < edgeMetricDim (Fork.graph q) ∧
    ¬ Problem31 (Fork.graph q)

end EdgeDimensions
