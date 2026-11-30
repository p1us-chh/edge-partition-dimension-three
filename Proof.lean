module

public import Target
meta import Defs
import Mathlib.Tactic

namespace EdgeDimensions

set_option maxRecDepth 40000
set_option maxHeartbeats 8000000

variable {V : Type*}

private local instance [DecidableEq V] (x y u v : V) : Decidable (SameEdge x y u v) := by
  unfold SameEdge
  infer_instance

/-- Integer distances are certified by descending walks and the unit slope on edges. -/
private theorem certified_row (G : SimpleGraph V) (z : V) (d : V → ℕ)
    (self : d z = 0) (slope : ∀ x y, G.Adj x y → d x ≤ d y + 1)
    (down : ∀ x, x ≠ z → ∃ y, G.Adj x y ∧ d y + 1 = d x) :
    (∀ x, G.Reachable z x) ∧ (∀ x, G.dist z x = d x) := by
  have walks (n : ℕ) : ∀ x, d x = n → ∃ p : G.Walk x z, p.length = n := by
    induction n with
    | zero =>
      intro x hx
      by_cases e : x = z
      · subst x; exact ⟨.nil, rfl⟩
      · obtain ⟨y, _, hy⟩ := down x e
        omega
    | succ n ih =>
      intro x hx
      have ne : x ≠ z := fun e => by subst x; omega
      obtain ⟨y, xy, hy⟩ := down x ne
      obtain ⟨p, hp⟩ := ih y (by omega)
      exact ⟨.cons xy p, by simpa using hp⟩
  have walk_bound {x y : V} (p : G.Walk x y) : d x ≤ d y + p.length := by
    induction p with
    | nil => simp
    | cons h p ih =>
      have := slope _ _ h
      simp only [SimpleGraph.Walk.length_cons]
      omega
  constructor
  · intro x
    obtain ⟨p, _⟩ := walks (d x) x rfl
    exact p.reachable.symm
  · intro x
    obtain ⟨p, hp⟩ := walks (d x) x rfl
    obtain ⟨s, hs⟩ := p.reachable.exists_walk_length_eq_dist
    rw [G.dist_comm (u := z) (v := x)]
    have hi := G.dist_le p
    have lo := walk_bound s
    omega

/-- A nonempty block attains its distance and bounds each of its member scores. -/
private theorem block_spec [Fintype V] {k : ℕ} (d : V → V → ℕ)
    {c : V → Fin k} (sur : Function.Surjective c) (i : Fin k) (x y : V) :
    (∃ z, c z = i ∧ edgeScore d z x y = blockScore d c i x y) ∧
    ∀ z, c z = i → blockScore d c i x y ≤ edgeScore d z x y := by
  let vals := (Finset.univ.filter fun z => c z = i).image fun z => edgeScore d z x y
  have mem {n : ℕ} : n ∈ vals ↔ ∃ z, c z = i ∧ edgeScore d z x y = n := by
    simp [vals]
  obtain ⟨z, hz⟩ := sur i
  have ne : vals.Nonempty := ⟨_, mem.mpr ⟨z, hz, rfl⟩⟩
  have val : blockScore d c i x y = vals.min' ne := dite_eq_left ne
  rw [val]
  exact ⟨mem.mp (Finset.min'_mem vals ne), fun w hw =>
    Finset.min'_le vals _ (mem.mpr ⟨w, hw, rfl⟩)⟩

private theorem block_hits [Fintype V] {k : ℕ} (d : V → V → ℕ)
    (self : ∀ v, d v v = 0) {c : V → Fin k} (sur : Function.Surjective c)
    (x y : V) : blockScore d c (c x) x y = 0 := by
  apply Nat.eq_zero_of_le_zero
  simpa [edgeScore, self] using (block_spec d sur (c x) x y).2 x rfl

private theorem three_neighbors [Fintype V] (G : SimpleGraph V) (d : V → V → ℕ)
    (self : ∀ v, d v v = 0)
    (slope : ∀ z x y, G.Adj x y → d z x ≤ d z y + 1)
    {v a b e : V} (va : G.Adj v a) (vb : G.Adj v b) (ve : G.Adj v e)
    (ab : a ≠ b) (ae : a ≠ e) (be : b ≠ e) {k : ℕ} (hk : k < 3) :
    ¬ HasColors G d k := by
  rintro ⟨c, sur, resolves⟩
  obtain ⟨j, cover⟩ : ∃ j : Fin k, ∀ i, i = c v ∨ i = j := by
    by_cases has : ∃ j, j ≠ c v
    · obtain ⟨j, hj⟩ := has
      refine ⟨j, fun i => ?_⟩
      simp only [Fin.ext_iff] at hj ⊢
      omega
    · exact ⟨c v, fun i => Or.inl (by by_contra ne; exact has ⟨i, ne⟩)⟩
  have apart {x y : V} (vx : G.Adj v x) (vy : G.Adj v y) (ne : x ≠ y) :
      blockScore d c j v x ≠ blockScore d c j v y := by
    intro equal
    have same := resolves v x v y vx vy (fun i => by
      rcases cover i with h | h
      · rw [h, block_hits d self sur v x, block_hits d self sur v y]
      · simpa only [h] using equal)
    rcases same with ⟨_, h⟩ | ⟨h, h'⟩
    · exact ne h
    · exact ne (h'.trans h)
  have bounds (x : V) (vx : G.Adj v x) :
      blockScore d c j v x ≤ blockScore d c j v v ∧
      blockScore d c j v v ≤ blockScore d c j v x + 1 := by
    obtain ⟨⟨t, ht, et⟩, lt⟩ := block_spec d sur j v v
    obtain ⟨⟨r, hr, er⟩, lr⟩ := block_spec d sur j v x
    have upper := lr t ht
    have lower := lt r hr
    have sl := slope r v x vx
    simp only [edgeScore, inf_of_le_left (le_refl _)] at et er lower upper
    omega
  have := bounds a va
  have := bounds b vb
  have := bounds e ve
  have := apart va vb ab
  have := apart va ve ae
  have := apart vb ve be
  omega

/-- Two specific edges require a landmark in a specified pair. -/
private theorem necessary_pair (G : SimpleGraph V) (d : V → V → ℕ) {s : Finset V}
    (hs : PointsResolve G d s) {x y u v p r : V} (hl : G.Adj x y) (hr : G.Adj u v)
    (ne : ¬ SameEdge x y u v)
    (others : ∀ z, z ≠ p → z ≠ r → edgeScore d z x y = edgeScore d z u v) :
    p ∈ s ∨ r ∈ s := by
  by_contra! none
  apply ne (hs x y u v hl hr ?_)
  intro z hz
  exact others z (fun e => none.1 (e ▸ hz)) (fun e => none.2 (e ▸ hz))

private def houseD : Fin 10 → Fin 10 → ℕ := ![
  ![0,3,4,2,1,3,4,1,1,2], ![3,0,2,4,2,1,1,4,3,1],
  ![4,2,0,5,3,1,1,5,4,2], ![2,4,5,0,2,4,5,1,1,3],
  ![1,2,3,2,0,2,3,2,1,1], ![3,1,1,4,2,0,2,4,3,1],
  ![4,1,1,5,3,2,0,5,4,2], ![1,4,5,1,2,4,5,0,2,3],
  ![1,3,4,1,1,3,4,2,0,2], ![2,1,2,3,1,1,2,3,2,0]]

private def houseColor : Fin 10 → Fin 3 := ![0,1,2,2,2,2,1,0,2,2]

private local instance : DecidableRel houses.Adj := by unfold houses; infer_instance

private theorem house_self : ∀ z, houseD z z = 0 := by decide +kernel

private theorem house_slope : ∀ z x y, houses.Adj x y → houseD z x ≤ houseD z y + 1 := by
  decide +kernel

private theorem house_correct :
    houses.Connected ∧ houses.dist = houseD := by
  have down : ∀ z x, x ≠ z → ∃ y, houses.Adj x y ∧ houseD z y + 1 = houseD z x := by
    decide +kernel
  have row z := certified_row houses z (houseD z) (house_self z) (house_slope z) (down z)
  exact ⟨houses.connected_iff_exists_forall_reachable.mpr ⟨0, (row 0).1⟩,
         funext fun z => funext (row z).2⟩

private theorem house_lower (s : Finset (Fin 10)) (res : PointsResolve houses houseD s) :
    4 ≤ s.card := by
  have bound : ∀ t : Finset (Fin 10),
      (0 ∈ t ∨ 3 ∈ t) → (1 ∈ t ∨ 2 ∈ t) → (5 ∈ t ∨ 6 ∈ t) →
      (7 ∈ t ∨ 8 ∈ t) → 4 ≤ t.card := by decide +kernel
  apply bound
  · apply necessary_pair houses houseD res (x := 0) (y := 8) (u := 3) (v := 8) <;> decide +kernel
  · apply necessary_pair houses houseD res (x := 1) (y := 5) (u := 2) (v := 5) <;> decide +kernel
  · apply necessary_pair houses houseD res (x := 1) (y := 5) (u := 1) (v := 6) <;> decide +kernel
  · apply necessary_pair houses houseD res (x := 0) (y := 7) (u := 0) (v := 8) <;> decide +kernel

public theorem houses_dimensions : HouseTarget := by
  obtain ⟨conn, metric⟩ := house_correct
  have deg : DegreeAtMost houses 3 := by
    intro v
    rw [Nat.card_eq_fintype_card]
    revert v
    decide +kernel
  refine ⟨⟨conn, fun v => (deg v).trans (by decide)⟩, deg, ?_, ?_⟩
  · rw [edgePartitionDim, metric]
    apply least_size
    · exact ⟨houseColor, by unfold Function.Surjective; decide +kernel, by decide +kernel⟩
    · intro k
      apply three_neighbors houses houseD house_self house_slope
        (v := 0) (a := 4) (b := 7) (e := 8) <;> first | exact k.isLt | decide +kernel
  · rw [edgeMetricDim, metric]
    apply least_size
    · exact ⟨{0,1,5,7}, by decide +kernel, by decide +kernel⟩
    · rintro k ⟨s, hk, hs⟩
      have := house_lower s hs
      omega

public theorem problem31_false : RefutationTarget := by
  obtain ⟨chem, _, hp, hm⟩ := houses_dimensions
  refine ⟨10, houses, chem, fun h => ?_⟩
  have := (h hp).2
  omega

namespace Fork

private theorem ends_ne {q} (e : Edge q) : (ends e).1 ≠ (ends e).2 := by
  cases e <;> simp [ends, Fin.ext_iff]

private theorem adj_ends {q} (e : Edge q) : (graph q).Adj (ends e).1 (ends e).2 :=
  ⟨ends_ne e, Or.inl ⟨e, rfl⟩⟩

private theorem on_edges {q} {P : Vertex q → Vertex q → Prop}
    (flip : ∀ x y, P x y → P y x) (each : ∀ e : Edge q, P (ends e).1 (ends e).2)
    {x y} (h : (graph q).Adj x y) : P x y := by
  rcases h.2 with ⟨e, he⟩ | ⟨e, he⟩
  · simpa only [he] using each e
  · apply flip
    simpa only [he] using each e

private def gap (a b : ℕ) := if a ≤ b then b-a else a-b

private theorem gap_comm (a b : ℕ) : gap a b = gap b a := by
  unfold gap
  split_ifs <;> omega

private def foot {q} : Vertex q → Fin (2*q+1)
  | .spine j => j
  | .stem i | .blue i | .red i => anchor i

private def height {q} : Vertex q → ℕ
  | .spine _ => 0
  | .stem _ => 1
  | .blue _ | .red _ => 2

private def t {q} (i : Fin q) : ℕ := 2*i.val+1

/-- Within a fork the two leaves are two steps apart. Between different
forks a shortest path reaches the spine, follows it and leaves it. -/
private def D {q} : Vertex q → Vertex q → ℕ
  | .spine x, .spine y => gap x y
  | .stem i, .spine y | .spine y, .stem i => 1 + gap (t i) y
  | .blue i, .spine y | .red i, .spine y | .spine y, .blue i | .spine y, .red i =>
      2 + gap (t i) y
  | .stem i, .stem j => if i = j then 0 else 2 + gap (t i) (t j)
  | .stem i, .blue j | .stem i, .red j | .blue i, .stem j | .red i, .stem j =>
      if i = j then 1 else 3 + gap (t i) (t j)
  | .blue i, .blue j | .red i, .red j => if i = j then 0 else 4 + gap (t i) (t j)
  | .blue i, .red j | .red i, .blue j => if i = j then 2 else 4 + gap (t i) (t j)

private theorem D_self {q} (x : Vertex q) : D x x = 0 := by cases x <;> simp [D, gap]

private theorem D_spine {q} (u : Vertex q) (j : Fin (2*q+1)) :
    D u (.spine j) = height u + gap (foot u).val j.val := by
  cases u <;> simp [D, height, foot, anchor, t]

private theorem D_slope {q} (u x y : Vertex q) (h : (graph q).Adj x y) :
    D u x ≤ D u y + 1 := by
  have both : D u x ≤ D u y + 1 ∧ D u y ≤ D u x + 1 := by
    apply on_edges (P := fun a b => D u a ≤ D u b + 1 ∧ D u b ≤ D u a + 1)
      (fun _ _ h => h.symm) _ h
    intro e
    cases u <;> cases e <;>
      simp [ends, D, gap, anchor, t, Fin.ext_iff] <;> split_ifs <;> omega
  exact both.1

private theorem step_spine {q} (a j : Fin (2*q+1)) (h : a ≠ j) :
    ∃ l : Fin (2*q+1), (graph q).Adj (.spine j) (.spine l) ∧
      gap a.val l.val + 1 = gap a.val j.val := by
  have hn : a.val ≠ j.val := fun hh => h (Fin.ext hh)
  by_cases lt : j.val < a.val
  · let f : Fin (2*q) := ⟨j.val, by omega⟩
    have eqj : f.castSucc = j := Fin.ext rfl
    refine ⟨f.succ, ?_, ?_⟩
    · simpa [ends, eqj] using adj_ends (Edge.spine f)
    · simp [f, gap]; split_ifs <;> omega
  · let f : Fin (2*q) := ⟨j.val-1, by omega⟩
    have eqj : f.succ = j := Fin.ext (by dsimp [f]; omega)
    refine ⟨f.castSucc, ?_, ?_⟩
    · simpa [ends, eqj] using (adj_ends (Edge.spine f)).symm
    · simp [f, gap]; split_ifs <;> omega

private theorem D_down {q} (u x : Vertex q) (hu : x ≠ u) :
    ∃ y, (graph q).Adj x y ∧ D u y + 1 = D u x := by
  cases x with
  | spine j =>
    by_cases same : foot u = j
    · subst j
      cases u with
      | spine j => exact (hu rfl).elim
      | stem i =>
        exact ⟨.stem i, adj_ends (.stem i), by simp [foot, D, t, anchor, gap]⟩
      | blue i =>
        exact ⟨.stem i, adj_ends (.stem i), by simp [foot, D, t, anchor, gap]⟩
      | red i =>
        exact ⟨.stem i, adj_ends (.stem i), by simp [foot, D, t, anchor, gap]⟩
    · obtain ⟨l, adj, length⟩ := step_spine (foot u) j same
      exact ⟨.spine l, adj, by simp only [D_spine]; omega⟩
  | stem i =>
    by_cases b : u = .blue i
    · subst u; exact ⟨.blue i, adj_ends (.blue i), by simp [D]⟩
    by_cases r : u = .red i
    · subst u; exact ⟨.red i, adj_ends (.red i), by simp [D]⟩
    refine ⟨.spine (anchor i), (adj_ends (.stem i)).symm, ?_⟩
    cases u with
    | spine j =>
      simp only [D, anchor, t]
      rw [gap_comm j.val]
      omega
    | stem j | blue j | red j =>
      simp_all [D, gap, anchor, t, Fin.ext_iff]
      split_ifs <;> omega
  | blue i =>
    refine ⟨.stem i, (adj_ends (.blue i)).symm, ?_⟩
    cases u <;> simp_all [D, Fin.ext_iff] <;> (try split_ifs) <;> omega
  | red i =>
    refine ⟨.stem i, (adj_ends (.red i)).symm, ?_⟩
    cases u <;> simp_all [D, Fin.ext_iff] <;> (try split_ifs) <;> omega

private theorem graph_metric (q : ℕ) :
    (graph q).Connected ∧ (graph q).dist = D := by
  have row (u : Vertex q) :=
    certified_row (graph q) u (D u) (D_self u) (D_slope u) (D_down u)
  exact ⟨(graph q).connected_iff_exists_forall_reachable.mpr ⟨.spine 0, (row _).1⟩,
    funext fun u => funext (row u).2⟩

private def vertexEquiv (q : ℕ) :
    Vertex q ≃ (Fin (2*q+1) ⊕ Fin q ⊕ Fin q ⊕ Fin q) where
  toFun
    | .spine j => .inl j
    | .stem i => .inr (.inl i)
    | .blue i => .inr (.inr (.inl i))
    | .red i => .inr (.inr (.inr i))
  invFun
    | .inl j => .spine j
    | .inr (.inl i) => .stem i
    | .inr (.inr (.inl i)) => .blue i
    | .inr (.inr (.inr i)) => .red i
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with j | i | i | i <;> rfl

private def edgeEquiv (q : ℕ) :
    Edge q ≃ (Fin (2*q) ⊕ Fin q ⊕ Fin q ⊕ Fin q) where
  toFun
    | .spine j => .inl j
    | .stem i => .inr (.inl i)
    | .blue i => .inr (.inr (.inl i))
    | .red i => .inr (.inr (.inr i))
  invFun
    | .inl j => .spine j
    | .inr (.inl i) => .stem i
    | .inr (.inr (.inl i)) => .blue i
    | .inr (.inr (.inr i)) => .red i
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with j | i | i | i <;> rfl

private theorem order (q : ℕ) : Fintype.card (Vertex q) = 5*q+1 := by
  rw [Fintype.card_congr (vertexEquiv q)]
  simp
  omega

private theorem tree (q : ℕ) : (graph q).IsTree := by
  have conn := (graph_metric q).1
  let toEdge (e : Edge q) : (graph q).edgeSet :=
    ⟨s((ends e).1, (ends e).2), adj_ends e⟩
  have onto : Function.Surjective toEdge := by
    rintro ⟨z, hz⟩
    obtain ⟨⟨x,y⟩, rfl⟩ := Sym2.mk_surjective z
    change (graph q).Adj x y at hz
    rcases hz.2 with ⟨e, he⟩ | ⟨e, he⟩
    · exact ⟨e, Subtype.ext (by simp [toEdge, he])⟩
    · refine ⟨e, Subtype.ext ?_⟩
      change s((ends e).1, (ends e).2) = s(x,y)
      simpa only [he] using (Sym2.eq_swap (a := y) (b := x))
  have up := Nat.card_le_card_of_surjective toEdge onto
  have low := conn.card_vert_le_card_edgeSet_add_one
  have ec : Nat.card (Edge q) = 5*q := by
    rw [Nat.card_eq_fintype_card, Fintype.card_congr (edgeEquiv q)]
    simp
    omega
  have vc : Nat.card (Vertex q) = 5*q+1 := by rw [Nat.card_eq_fintype_card, order]
  exact (graph q).isTree_iff_connected_and_card.mpr ⟨conn, by omega⟩

private def origin {q} (e : Edge q) (b : Bool) : Vertex q :=
  if b then (ends e).2 else (ends e).1

private def dest {q} (e : Edge q) (b : Bool) : Vertex q :=
  if b then (ends e).1 else (ends e).2

private theorem represent {q} {x y : Vertex q} (h : (graph q).Adj x y) :
    ∃ e : Edge q, ∃ b : Bool, origin e b = x ∧ dest e b = y := by
  rcases h.2 with ⟨e, he⟩ | ⟨e, he⟩
  · exact ⟨e, false, by simp [origin, he], by simp [dest, he]⟩
  · exact ⟨e, true, by simp [origin, he], by simp [dest, he]⟩

private def port {q} : Vertex q → Vertex q → Fin 3
  | .spine j, .spine l => if l.val < j.val then 0 else 1
  | .spine _, _ => 2
  | .stem _, .blue _ => 1
  | .stem _, .red _ => 2
  | _, _ => 0

private theorem port_determines {q} (e f : Edge q) (b c : Bool)
    (v : origin e b = origin f c)
    (h : port (origin e b) (dest e b) = port (origin f c) (dest f c)) :
    dest e b = dest f c := by
  cases e <;> cases f <;> cases b <;> cases c <;>
    simp_all [origin, dest, ends, port, anchor, Fin.ext_iff]
  omega

private theorem degree_bound (q : ℕ) : DegreeAtMost (graph q) 3 := by
  intro v
  let code (w : (graph q).neighborSet v) : Fin 3 := port v w.val
  have inj : Function.Injective code := by
    rintro ⟨y, hy⟩ ⟨z, hz⟩ heq
    obtain ⟨e, b, h1, h2⟩ := represent hy
    obtain ⟨f, c, h3, h4⟩ := represent hz
    apply Subtype.ext
    change port v y = port v z at heq
    exact h2.symm.trans ((port_determines e f b c (h1.trans h3.symm)
      (by simpa only [h1, h2, h3, h4] using heq)).trans h4)
  simpa using Nat.card_le_card_of_injective code inj

private theorem lift_scores {q} {I : Type*} (score : I → Vertex q → Vertex q → ℕ)
    (flip : ∀ i x y, score i x y = score i y x)
    (inj : ∀ e f : Edge q, (∀ i, score i (ends e).1 (ends e).2 =
                                     score i (ends f).1 (ends f).2) → e = f)
    (x y u v : Vertex q) (xy : (graph q).Adj x y) (uv : (graph q).Adj u v)
    (h : ∀ i, score i x y = score i u v) : SameEdge x y u v := by
  obtain ⟨e, b, rfl, rfl⟩ := represent xy
  obtain ⟨f, c, rfl, rfl⟩ := represent uv
  have norm (i : I) (g : Edge q) (tag : Bool) :
      score i (origin g tag) (dest g tag) = score i (ends g).1 (ends g).2 := by
    cases tag
    · rfl
    · exact flip _ _ _
  have eq := inj e f (fun i => (norm i e b).symm.trans ((h i).trans (norm i f c)))
  subst f
  cases b <;> cases c <;> simp [origin, dest, SameEdge]

private def color {q} : Vertex q → Fin 3
  | .spine j => if j.val = 0 then 0 else 1
  | .stem _ | .blue _ => 2
  | .red _ => 1

private theorem color_sur {q} (hq : 2 ≤ q) : Function.Surjective (color (q := q)) := by
  let i : Fin q := ⟨0, by omega⟩
  intro j
  fin_cases j
  · exact ⟨.spine 0, rfl⟩
  · exact ⟨.red i, rfl⟩
  · exact ⟨.stem i, rfl⟩

private theorem only_root {q} (v : Vertex q) : color v = 0 ↔ v = .spine 0 := by
  cases v with
  | spine j =>
    by_cases h : j.val = 0
    · have eq : j = 0 := Fin.ext h
      subst j
      simp [color]
    · have ne : j ≠ 0 := fun eq => h (congrArg Fin.val eq)
      simp [color, h, ne]
  | stem i | blue i | red i => simp [color]

private theorem level_zero {q} (hq : 2 ≤ q) (x y : Vertex q) :
    blockScore D color 0 x y = edgeScore D (.spine 0) x y := by
  obtain ⟨z, hz, equality⟩ := (block_spec D (color_sur hq) 0 x y).1
  rw [(only_root z).mp hz] at equality
  exact equality.symm

private theorem block_zero {q} (hq : 2 ≤ q) (c : Fin 3) (x y : Vertex q) :
    blockScore D color c x y = 0 ↔ color x = c ∨ color y = c := by
  have sur := color_sur hq
  have eqZero (u v : Vertex q) : D u v = 0 ↔ u = v := by
    rw [← (graph_metric q).2]
    exact (graph_metric q).1.dist_eq_zero_iff
  constructor
  · intro h
    obtain ⟨z, hz, he⟩ := (block_spec D sur c x y).1
    rw [h] at he
    change min (D z x) (D z y) = 0 at he
    rcases (show D z x = 0 ∨ D z y = 0 by omega) with hzx | hzy
    · exact Or.inl ((eqZero _ _).mp hzx ▸ hz)
    · exact Or.inr ((eqZero _ _).mp hzy ▸ hz)
  · rintro (h | h)
    · simpa [← h] using block_hits D D_self sur x y
    · have bound := (block_spec D sur c x y).2 y h
      simpa [edgeScore, D_self] using bound

private def level {q} : Edge q → ℕ
  | .spine j => j.val
  | .stem i => 2*i.val+1
  | .blue i | .red i => 2*i.val+2

private def touchesRed {q} : Edge q → Prop | .blue _ => False | _ => True
private def touchesBlue {q} : Edge q → Prop | .spine _ => False | _ => True

private theorem root_level {q} (e : Edge q) :
    edgeScore D (.spine 0) (ends e).1 (ends e).2 = level e := by
  cases e <;> simp [edgeScore, D, ends, level, t, gap, anchor] <;> omega

private theorem touches_red {q} (e : Edge q) :
    (color (ends e).1 = 1 ∨ color (ends e).2 = 1) ↔ touchesRed e := by
  cases e <;> simp [ends, color, anchor, touchesRed]

private theorem touches_blue {q} (e : Edge q) :
    (color (ends e).1 = 2 ∨ color (ends e).2 = 2) ↔ touchesBlue e := by
  cases e <;> simp [ends, color, anchor, touchesBlue]
  split_ifs <;> decide

private theorem code_inj {q} (e f : Edge q) (l : level e = level f)
    (r : touchesRed e ↔ touchesRed f) (b : touchesBlue e ↔ touchesBlue f) : e = f := by
  cases e <;> cases f <;> simp_all [level, touchesRed, touchesBlue, Fin.ext_iff] <;> omega

private theorem color_resolves {q} (hq : 2 ≤ q) :
    ColorsResolve (graph q) D color := by
  apply lift_scores (fun i x y => blockScore D color i x y)
  · intro i x y
    have flip : (fun z => edgeScore D z x y) = (fun z => edgeScore D z y x) :=
      funext fun _ => min_comm .. 
    unfold blockScore
    rw [flip]
  · intro e f h
    apply code_inj
    · simpa only [level_zero hq, root_level] using h 0
    · rw [← touches_red e, ← touches_red f, ← block_zero hq, ← block_zero hq, h 1]
    · rw [← touches_blue e, ← touches_blue f, ← block_zero hq, ← block_zero hq, h 2]

private theorem partition_dim {q} (hq : 2 ≤ q) : edgePartitionDim (graph q) = 3 := by
  rw [edgePartitionDim, (graph_metric q).2]
  apply least_size ⟨color, color_sur hq, color_resolves hq⟩
  intro k
  let i : Fin q := ⟨0, by omega⟩
  exact three_neighbors (graph q) D D_self D_slope
    (adj_ends (.stem i)).symm (adj_ends (.blue i)) (adj_ends (.red i))
    (by simp [ends]) (by simp [ends]) (by simp [ends]) k.isLt

private def signal {q} (i : Fin q) : Edge q → ℕ
  | .spine j => 2 + min (gap (t i) j.val) (gap (t i) (j.val+1))
  | .stem j => if i = j then 1 else 2 + gap (t i) (t j)
  | .blue j => if i = j then 0 else 3 + gap (t i) (t j)
  | .red j => if i = j then 1 else 3 + gap (t i) (t j)

private theorem blue_signal {q} (i : Fin q) (e : Edge q) :
    edgeScore D (.blue i) (ends e).1 (ends e).2 = signal i e := by
  cases e <;> simp [edgeScore, D, ends, signal, t, anchor] <;> split_ifs <;> omega

private def owner {q} : Edge q → Option (Fin q)
  | .spine _ => none
  | .stem i | .blue i | .red i => some i

private theorem small_signal {q} (i : Fin q) (e : Edge q) :
    signal i e < 2 ↔ owner e = some i := by
  cases e with
  | spine j =>
    simp [signal, owner]
    omega
  | stem j | blue j | red j =>
    by_cases eq : i = j
    · subst j; simp [signal, owner]
    · have rev := Ne.symm eq
      simp [signal, owner, eq, rev]
      omega

private theorem left_reading {q} (hq : 2 ≤ q) (j : Fin (2*q)) :
    signal ⟨0, by omega⟩ (.spine j) = if j.val = 0 then 2 else j.val+1 := by
  simp [signal, t, gap]
  split_ifs <;> omega

private theorem right_reading {q} (hq : 2 ≤ q) (j : Fin (2*q)) (hj : j.val ≤ 1) :
    signal ⟨q-1, by omega⟩ (.spine j) = 2*q-j.val := by
  simp [signal, t, gap]
  split_ifs <;> omega

private theorem spine_separated {q} (hq : 2 ≤ q) (j k : Fin (2*q))
    (h : ∀ i, signal i (.spine j) = signal i (.spine k)) : j = k := by
  have l := h ⟨0, by omega⟩
  rw [left_reading hq, left_reading hq] at l
  by_contra ne
  have nv : j.val ≠ k.val := fun he => ne (Fin.ext he)
  have small : j.val ≤ 1 ∧ k.val ≤ 1 := by split_ifs at l <;> omega
  have r := h ⟨q-1, by omega⟩
  rw [right_reading hq j small.1, right_reading hq k small.2] at r
  omega

private theorem twig_separated {q} (e f : Edge q) (i j : Fin q) (ne : i ≠ j)
    (he : owner e = some j) (hf : owner f = some j)
    (home : signal j e = signal j f) (away : signal i e = signal i f) : e = f := by
  cases e <;> cases f <;> simp_all [owner, signal]

private theorem signal_injective {q} (hq : 2 ≤ q) (e f : Edge q)
    (h : ∀ i, signal i e = signal i f) : e = f := by
  have pick (i : Fin q) : owner e = some i ↔ owner f = some i := by
    rw [← small_signal, ← small_signal, h i]
  cases he : owner e with
  | none =>
    cases hf : owner f with
    | some i => simpa [he] using (pick i).2 hf
    | none =>
      cases e <;> cases f <;> simp [owner] at he hf
      exact congrArg Edge.spine (spine_separated hq _ _ h)
  | some j =>
    have hf := (pick j).1 he
    obtain ⟨i, ne⟩ : ∃ i : Fin q, i ≠ j := by
      by_cases zero : j.val = 0
      · exact ⟨⟨1, by omega⟩, fun eq => by have := congrArg Fin.val eq; simp_all⟩
      · exact ⟨⟨0, by omega⟩, fun eq => zero (congrArg Fin.val eq).symm⟩
    exact twig_separated e f i j ne he hf (h j) (h i)

private theorem must_hit_arms {q} (s : Finset (Vertex q)) (hs : PointsResolve (graph q) D s)
    (i : Fin q) : Vertex.blue i ∈ s ∨ Vertex.red i ∈ s := by
  apply necessary_pair (graph q) D hs (adj_ends (Edge.blue i)) (adj_ends (Edge.red i))
  · simp [ends, SameEdge]
  · intro z hb hr
    cases z <;> simp_all [edgeScore, ends, D]

private theorem points_lower {q} (s : Finset (Vertex q)) (hs : PointsResolve (graph q) D s) :
    q ≤ s.card := by
  let select (i : Fin q) : s := if h : Vertex.blue i ∈ s then ⟨.blue i, h⟩ else
    ⟨.red i, (must_hit_arms s hs i).resolve_left h⟩
  have inj : Function.Injective select := by
    intro i j eq
    have val := congrArg Subtype.val eq
    dsimp only [select] at val
    split_ifs at val <;> simp_all
  simpa using Fintype.card_le_of_injective select inj

private theorem metric_dim {q} (hq : 2 ≤ q) : edgeMetricDim (graph q) = q := by
  rw [edgeMetricDim, (graph_metric q).2]
  apply least_size
  · let s : Finset (Vertex q) := Finset.univ.image Vertex.blue
    refine ⟨s, ?_, ?_⟩
    · dsimp only [s]
      rw [Finset.card_image_of_injective _ (fun _ _ he => Vertex.blue.inj he)]
      simp
    · intro x y u v xy uv equal
      exact lift_scores (fun (i : Fin q) => edgeScore D (.blue i))
        (fun _ _ _ => min_comm ..)
        (fun e f h => signal_injective hq e f (fun i => by simpa only [blue_signal] using h i))
        x y u v xy uv (fun i => equal (.blue i) (by simp [s]))
  · rintro k ⟨s, hs, resolves⟩
    have := points_lower s resolves
    omega

end Fork

public theorem fork_tree_dimensions : FamilyTarget :=
  fun q hq => ⟨Fork.tree q, Fork.degree_bound q, Fork.order q,
    Fork.partition_dim hq, Fork.metric_dim hq⟩

public theorem unbounded_at_three : UnboundedTarget := by
  intro bound
  let q := bound+4
  obtain ⟨tree, deg, _, hp, hm⟩ := fork_tree_dimensions q (by dsimp [q]; omega)
  refine ⟨q, tree, ⟨tree.connected, fun v => (deg v).trans (by decide)⟩, hp, ?_, ?_⟩
  · dsimp [q] at *
    omega
  · intro h
    have := (h hp).2
    dsimp [q] at *
    omega

end EdgeDimensions

#print axioms EdgeDimensions.houses_dimensions
#print axioms EdgeDimensions.fork_tree_dimensions
#print axioms EdgeDimensions.problem31_false
#print axioms EdgeDimensions.unbounded_at_three
