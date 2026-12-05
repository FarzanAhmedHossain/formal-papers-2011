module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Dennunzio, Enrico Formenti, Julien
   Provillard, "Non-Uniform Cellular Automata: classes, dynamics, and decidability",
   arXiv:1107.5228 (v1), https://arxiv.org/abs/1107.5228. Original paper copyright (c) 2011 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1107_5228.DeBruijnSurjectivity
public import PaperLib.Computability.Complexity.MiddleStep

/-!
# Product Graphs, Injectivity Decidability, and General `pν`-CA Decidability

This module formalizes the product graph, the reduced product graph, the decidability of
injectivity for period-`1` spatially periodic non-uniform cellular automata (`pν`-CA), and the
decidability of surjectivity and injectivity for arbitrary `pν`-CA from Section 5 of *Non-Uniform
Cellular Automata: classes, dynamics, and decidability* (`arXiv:1107.5228v1`) by Alberto Dennunzio,
Enrico Formenti, and Julien Provillard under standard Lean axioms.

## Main declarations

* **Product and reduced product graphs**: `ProductVertex`, `ProductGraph`, `productGraph`, `InSCC`,
  `ReducedProductGraph`, `reducedProductGraph`, `ReducedProductGraph.IsInitial`,
  `ReducedProductGraph.IsFinal`, `ReducedProductGraph.IsAcceptingPath`,
  `ReducedProductGraph.Recognizes`.
* **Injectivity and general `pν`-CA decidability**:
  `injective_iff_productGraph_no_accepting_one_edge`,
  `injective_iff_reducedProductGraph_subset_zeros`, `decidable_injective_pnuCA_periodOne_of_pos`,
  `decidable_injective_pnuCA_periodOne`, `decidable_surjective_pnuCA`, `decidable_injective_pnuCA`.

## Source correspondence

Section 5 (lines 848–922) of `latajou.tex` (`arXiv:1107.5228v1`):
Definition 5.2 (lines 851–893), Lemma 5.2 (`\label{prop:inj-dec-p-1}`, lines 895–914), and
Theorem 5.1 (lines 916–922).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1107_5228

universe u

/-! ### Finite graph walks and constructive reachability decidability -/

section WalkHelpers
private def IsWalk {V : Type*} (R : V → V → Prop) (m : ℕ) (u v : V) (w : ℕ → V) : Prop :=
  w 0 = u ∧ w m = v ∧ ∀ i < m, R (w i) (w (i + 1))

private def bridgeWalk {V : Type*} (m₁ : ℕ) (w₁ w₂ : ℕ → V) (t : ℕ) : V :=
  if t ≤ m₁ then w₁ t else w₂ (t - (m₁ + 1))

private lemma isWalk_bridge {V : Type*} {R : V → V → Prop} {m₁ m₂ : ℕ} {c₁ u v c₂ : V}
    {w₁ w₂ : ℕ → V} (hw₁ : IsWalk R m₁ c₁ u w₁) (huv : R u v) (hw₂ : IsWalk R m₂ v c₂ w₂) :
    IsWalk R (m₁ + 1 + m₂) c₁ c₂ (bridgeWalk m₁ w₁ w₂) := by
  refine ⟨by simp [bridgeWalk, hw₁.1], ?_, fun i hi ↦ ?_⟩
  · simp [bridgeWalk, ite_eq_right (by omega : ¬ (m₁ + 1 + m₂ ≤ m₁)), hw₂.2.1]
  · rcases lt_trichotomy i m₁ with hlt | rfl | hgt
    · simp only [bridgeWalk, ite_eq_left (by omega : i ≤ m₁), ite_eq_left (by omega : i + 1 ≤ m₁)]
      exact hw₁.2.2 i hlt
    · simp [bridgeWalk, hw₁.2.1, hw₂.1, huv]
    · simp only [bridgeWalk, ite_eq_right (by omega : ¬ (i ≤ m₁)),
        ite_eq_right (by omega : ¬ (i + 1 ≤ m₁)),
        show i + 1 - (m₁ + 1) = i - (m₁ + 1) + 1 by omega]
      exact hw₂.2.2 (i - (m₁ + 1)) (by omega)

private lemma isWalk_of_reachesExact {V : Type*} {R : V → V → Prop} {m : ℕ} {u v : V}
    (h : Relation.ReachesExact R m u v) : ∃ w : ℕ → V, IsWalk R m u v w := by
  obtain ⟨w, h0, hm, hst⟩ := Relation.reachesExact_iff_exists_finWalk.mp h
  refine ⟨fun t ↦ w ⟨min t m, by omega⟩, by simpa using h0, ?_, fun i hi ↦ ?_⟩
  · simpa [Fin.last] using hm
  · simpa [Nat.min_eq_left (by omega : i ≤ m), Nat.min_eq_left (by omega : i + 1 ≤ m)] using
      hst ⟨i, hi⟩

private lemma exists_walk_of_reflTransGen {V : Type*} {R : V → V → Prop} {u v : V}
    (h : Relation.ReflTransGen R u v) : ∃ m : ℕ, ∃ w : ℕ → V, IsWalk R m u v w :=
  let ⟨m, hm⟩ := Relation.reflTransGen_iff_exists_reachesExact.mp h
  ⟨m, isWalk_of_reachesExact hm⟩

private lemma exists_pos_walk_of_transGen {V : Type*} {R : V → V → Prop} {u v : V}
    (h : Relation.TransGen R u v) : ∃ m : ℕ, 0 < m ∧ ∃ w : ℕ → V, IsWalk R m u v w :=
  let ⟨m, hm⟩ := Relation.transGen_iff_exists_reachesExact_succ.mp h
  ⟨m + 1, Nat.succ_pos m, isWalk_of_reachesExact hm⟩

private lemma natWalk_prefix_reflTransGen {V : Type*} {R : V → V → Prop} {w : ℕ → V} {m : ℕ}
    (hw : ∀ i < m, R (w i) (w (i + 1))) {a b : ℕ} (hab : a ≤ b) (hbm : b ≤ m) :
    Relation.ReflTransGen R (w a) (w b) := by
  induction b with
  | zero =>
    obtain rfl : a = 0 := by omega
    exact .refl
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact .refl
    · exact (ih (by omega) (by omega)).tail (hw b (by omega))

private lemma reflTransGen_of_int_step {V : Type*} {R : V → V → Prop} (π : ℤ → V)
    (hstep : ∀ j : ℤ, R (π j) (π (j + 1))) {a b : ℤ} (hab : a ≤ b) :
    Relation.ReflTransGen R (π a) (π b) := by
  suffices ∀ d : ℕ, Relation.ReflTransGen R (π a) (π (a + (d : ℤ))) from
    (show a + (((b - a).toNat : ℕ) : ℤ) = b by omega) ▸ this (b - a).toNat
  intro d; induction d with
  | zero => rw [Int.ofNat_zero, add_zero]
  | succ d ih =>
    rw [show a + ((d + 1 : ℕ) : ℤ) = (a + (d : ℤ)) + 1 by push_cast; ring]; exact ih.tail (hstep _)

private lemma transGen_of_int_step {V : Type*} {R : V → V → Prop} (π : ℤ → V)
    (hstep : ∀ j : ℤ, R (π j) (π (j + 1))) {a b : ℤ} (hab : a < b) :
    Relation.TransGen R (π a) (π b) :=
  Relation.TransGen.head'_iff.mpr ⟨π (a + 1), hstep a, reflTransGen_of_int_step π hstep (by omega)⟩

private lemma exists_nat_lt_eq {V : Type*} [Finite V] (f : ℕ → V) :
    ∃ i j : ℕ, i < j ∧ f i = f j := by
  let _ : Fintype V := Fintype.ofFinite V
  have hlt : Fintype.card V < Fintype.card (Fin (Fintype.card V + 1)) := by
    rw [Fintype.card_fin]; omega
  obtain ⟨t₁, t₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun t ↦ f t.1) hlt
  exact if h12 : t₁.1 < t₂.1 then ⟨t₁.1, t₂.1, h12, heq⟩
    else ⟨t₂.1, t₁.1, Nat.lt_of_le_of_ne (Nat.not_lt.mp h12) (Fin.val_ne_of_ne hne.symm), heq.symm⟩

private def decidableReflTransGen {V : Type*} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) [DecidableRel R] (u v : V) : Decidable (Relation.ReflTransGen R u v) :=
  decidable_of_iff (Relation.SavitchReach R (Nat.clog 2 (Fintype.card V)) u v)
    (Relation.savitchReach_clog_iff_reflTransGen R u v)

private def decidableTransGen {V : Type*} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) [DecidableRel R] (u v : V) : Decidable (Relation.TransGen R u v) :=
  let _ := decidableReflTransGen R
  decidable_of_iff (∃ z : V, R u z ∧ Relation.ReflTransGen R z v) Relation.TransGen.head'_iff.symm
end WalkHelpers

/-! ### Product graph `P` and reduced product graph `D` -/

section ProductAndReducedGraphs

/-- Vertex type `V × V` of the product graph for alphabet `A`, cutoff `k`, and radius `r`. -/
abbrev ProductVertex (A : Type*) (k r : ℕ) : Type _ := DeBruijnVertex A k r × DeBruijnVertex A k r

/-- Product graph `P = (V × V, W, ℓ_P)` over alphabet `A`, cutoff `k`, and radius `r`. -/
structure ProductGraph (A : Type*) (k r : ℕ) where
  /-- Directed adjacency relation on `ProductVertex A k r`. -/
  Adj : ProductVertex A k r → ProductVertex A k r → Prop
  /-- Binary edge label `ℓ_P : (V × V)^2 → Fin 2`. -/
  edgeLabel : ProductVertex A k r → ProductVertex A k r → Fin 2

variable {A : Type*} {k r : ℕ}

/-- Vertex type of a `ProductGraph A k r`. -/
abbrev ProductGraph.Vertex (_ : ProductGraph A k r) : Type _ := ProductVertex A k r

/-- Product graph `P` associated to a period-`1` `pν`-CA `H` of uniform radius `0 < r`. -/
noncomputable def productGraph (H : NonUniformCA A) (k r : ℕ) (hr : 0 < r)
    (f g : (Fin (2 * r + 1) → A) → A) (hH : IsRNUCAWith H r) : ProductGraph A k r :=
  let G := deBruijnGraph H k r hr f g hH
  { Adj := fun x y ↦ x.1.2 = x.2.2 ∧ y.1.2 = y.2.2 ∧ G.Adj x.1 y.1 ∧ G.Adj x.2 y.2 ∧
      G.edgeLabel x.1 y.1 = G.edgeLabel x.2 y.2
    edgeLabel := fun x y ↦ @ite _ (x.1.1 = x.2.1 ∧ y.1.1 = y.2.1) (Classical.propDecidable _) 0 1 }
/-- Adjacency characterization for `productGraph`. -/
@[simp, grind =]
theorem productGraph_adj (H : NonUniformCA A) (k r : ℕ) (hr : 0 < r)
    (f g : (Fin (2 * r + 1) → A) → A) (hH : IsRNUCAWith H r) (x y : ProductVertex A k r) :
    (productGraph H k r hr f g hH).Adj x y ↔
      x.1.2 = x.2.2 ∧ y.1.2 = y.2.2 ∧ (deBruijnGraph H k r hr f g hH).Adj x.1 y.1 ∧
        (deBruijnGraph H k r hr f g hH).Adj x.2 y.2 ∧
        (deBruijnGraph H k r hr f g hH).edgeLabel x.1 y.1 =
          (deBruijnGraph H k r hr f g hH).edgeLabel x.2 y.2 := by rfl
/-- Edge-label zero characterization for `productGraph`. -/
@[simp]
theorem productGraph_edgeLabel_eq_zero_iff (H : NonUniformCA A) (k r : ℕ) (hr : 0 < r)
    (f g : (Fin (2 * r + 1) → A) → A) (hH : IsRNUCAWith H r) (x y : ProductVertex A k r) :
    (productGraph H k r hr f g hH).edgeLabel x y = 0 ↔ x.1.1 = x.2.1 ∧ y.1.1 = y.2.1 := by
  dsimp only [productGraph]; split_ifs with h <;> simp [h]
/-- Edge-label one characterization for `productGraph`. -/
@[simp]
theorem productGraph_edgeLabel_eq_one_iff (H : NonUniformCA A) (k r : ℕ) (hr : 0 < r)
    (f g : (Fin (2 * r + 1) → A) → A) (hH : IsRNUCAWith H r) (x y : ProductVertex A k r) :
    (productGraph H k r hr f g hH).edgeLabel x y = 1 ↔ ¬ (x.1.1 = x.2.1 ∧ y.1.1 = y.2.1) := by
  dsimp only [productGraph]; split_ifs with h <;> simp [h]

/-- Membership of a vertex `x` in a non-transient strongly connected component of `P`. -/
def InSCC (P : ProductGraph A k r) (x : P.Vertex) : Prop := Relation.TransGen P.Adj x x
/-- Definitional expansion of `InSCC`. -/
theorem inSCC_def (P : ProductGraph A k r) (x : P.Vertex) :
    InSCC P x = Relation.TransGen P.Adj x x := by rfl
/-- Characterization of `InSCC P x`. -/
@[simp, grind =]
theorem inSCC_iff {P : ProductGraph A k r} {x : P.Vertex} :
    InSCC P x ↔ Relation.TransGen P.Adj x x := by rfl

/-- Reduced product graph `D` over alphabet `A`, cutoff `k`, and radius `r`. -/
structure ReducedProductGraph (A : Type*) (k r : ℕ) where
  /-- Vertex membership predicate of the subgraph `D`. -/
  HasVertex : ProductVertex A k r → Prop
  /-- Directed edge relation of the subgraph `D`. -/
  Adj : ProductVertex A k r → ProductVertex A k r → Prop
  /-- Edge labeling inherited from the ambient product graph. -/
  edgeLabel : ProductVertex A k r → ProductVertex A k r → Fin 2

/-- Reduced product graph `D` of `P`, containing all SCCs of `P` and paths between SCCs. -/
def reducedProductGraph (P : ProductGraph A k r) : ReducedProductGraph A k r where
  HasVertex x := ∃ c₁ c₂ : P.Vertex, InSCC P c₁ ∧ InSCC P c₂ ∧
    Relation.ReflTransGen P.Adj c₁ x ∧ Relation.ReflTransGen P.Adj x c₂
  Adj x y := ∃ c₁ c₂ : P.Vertex, InSCC P c₁ ∧ InSCC P c₂ ∧
    Relation.ReflTransGen P.Adj c₁ x ∧ P.Adj x y ∧ Relation.ReflTransGen P.Adj y c₂
  edgeLabel := P.edgeLabel
/-- Vertex membership characterization for `reducedProductGraph P`. -/
@[simp, grind =]
theorem reducedProductGraph_hasVertex (P : ProductGraph A k r) (x : ProductVertex A k r) :
    (reducedProductGraph P).HasVertex x ↔ ∃ c₁ c₂ : P.Vertex, InSCC P c₁ ∧ InSCC P c₂ ∧
      Relation.ReflTransGen P.Adj c₁ x ∧ Relation.ReflTransGen P.Adj x c₂ := by rfl
/-- Adjacency characterization for `reducedProductGraph P`. -/
@[simp, grind =]
theorem reducedProductGraph_adj (P : ProductGraph A k r) (x y : ProductVertex A k r) :
    (reducedProductGraph P).Adj x y ↔ ∃ c₁ c₂ : P.Vertex, InSCC P c₁ ∧ InSCC P c₂ ∧
      Relation.ReflTransGen P.Adj c₁ x ∧ P.Adj x y ∧ Relation.ReflTransGen P.Adj y c₂ := by rfl
/-- Edge-label evaluation for `reducedProductGraph P`. -/
@[simp]
theorem reducedProductGraph_edgeLabel (P : ProductGraph A k r) (x y : ProductVertex A k r) :
    (reducedProductGraph P).edgeLabel x y = P.edgeLabel x y := by rfl

/-- Initial state predicate `{((u, -k), (v, -k))}` in a `ReducedProductGraph`. -/
def ReducedProductGraph.IsInitial (D : ReducedProductGraph A k r) (x : ProductVertex A k r) :
    Prop := x.1.2.1 = -(k : ℤ) ∧ x.2.2.1 = -(k : ℤ) ∧ D.HasVertex x
/-- Characterization of `ReducedProductGraph.IsInitial`. -/
@[simp, grind =]
theorem ReducedProductGraph.isInitial_iff {D : ReducedProductGraph A k r}
    {x : ProductVertex A k r} :
    D.IsInitial x ↔ x.1.2.1 = -(k : ℤ) ∧ x.2.2.1 = -(k : ℤ) ∧ D.HasVertex x := by rfl

/-- Final state predicate `{((u, k + 1), (v, k + 1))}` in a `ReducedProductGraph`. -/
def ReducedProductGraph.IsFinal (D : ReducedProductGraph A k r) (x : ProductVertex A k r) :
    Prop := x.1.2.1 = (k : ℤ) + 1 ∧ x.2.2.1 = (k : ℤ) + 1 ∧ D.HasVertex x
/-- Characterization of `ReducedProductGraph.IsFinal`. -/
@[simp, grind =]
theorem ReducedProductGraph.isFinal_iff {D : ReducedProductGraph A k r} {x : ProductVertex A k r} :
    D.IsFinal x ↔ x.1.2.1 = (k : ℤ) + 1 ∧ x.2.2.1 = (k : ℤ) + 1 ∧ D.HasVertex x := by rfl

/-- Accepting path predicate in a `ReducedProductGraph`. -/
def ReducedProductGraph.IsAcceptingPath (D : ReducedProductGraph A k r) {m : ℕ}
    (p : Fin (m + 1) → ProductVertex A k r) : Prop :=
  D.IsInitial (p 0) ∧ D.IsFinal (p ⟨m, Nat.lt_succ_self m⟩) ∧
    ∀ i : Fin m, D.Adj (p i.castSucc) (p i.succ)
/-- Characterization of `ReducedProductGraph.IsAcceptingPath`. -/
@[simp, grind =]
theorem ReducedProductGraph.isAcceptingPath_iff {D : ReducedProductGraph A k r} {m : ℕ}
    {p : Fin (m + 1) → ProductVertex A k r} :
    D.IsAcceptingPath p ↔ D.IsInitial (p 0) ∧ D.IsFinal (p ⟨m, Nat.lt_succ_self m⟩) ∧
      ∀ i : Fin m, D.Adj (p i.castSucc) (p i.succ) := by rfl

/-- Recognition of a binary word `w : Fin m → Fin 2` by `D` (`w ∈ L(D)`). -/
def ReducedProductGraph.Recognizes (D : ReducedProductGraph A k r) {m : ℕ}
    (w : Fin m → Fin 2) : Prop :=
  ∃ p : Fin (m + 1) → ProductVertex A k r, D.IsAcceptingPath p ∧
    ∀ i : Fin m, D.edgeLabel (p i.castSucc) (p i.succ) = w i
/-- Characterization of `ReducedProductGraph.Recognizes`. -/
@[simp, grind =]
theorem ReducedProductGraph.recognizes_iff {D : ReducedProductGraph A k r} {m : ℕ}
    {w : Fin m → Fin 2} :
    D.Recognizes w ↔ ∃ p : Fin (m + 1) → ProductVertex A k r, D.IsAcceptingPath p ∧
      ∀ i : Fin m, D.edgeLabel (p i.castSucc) (p i.succ) = w i := by rfl

end ProductAndReducedGraphs

/-! ### Injectivity characterization and decidability for period-1 and general `pν`-CA -/

section InjectivityAndGeneralDecidability

private lemma productGraph_level_le_of_adj {A : Type*} {H : NonUniformCA A} {k r : ℕ} {hr : 0 < r}
    {f g : (Fin (2 * r + 1) → A) → A} {hH : IsRNUCAWith H r} {x y : ProductVertex A k r}
    (h : (productGraph H k r hr f g hH).Adj x y) : x.1.2.1 ≤ y.1.2.1 := by
  rw [productGraph_adj, deBruijnGraph_adj] at h
  rcases h.2.2.1.2 with ⟨h1, h2⟩ | h12 | ⟨h1, h2⟩ <;> omega

private lemma productGraph_level_le_of_reflTransGen {A : Type*} {H : NonUniformCA A} {k r : ℕ}
    {hr : 0 < r} {f g : (Fin (2 * r + 1) → A) → A} {hH : IsRNUCAWith H r}
    {x y : ProductVertex A k r}
    (h : Relation.ReflTransGen (productGraph H k r hr f g hH).Adj x y) : x.1.2.1 ≤ y.1.2.1 := by
  induction h with
  | refl => exact le_rfl
  | tail _ hstep ih => exact ih.trans (productGraph_level_le_of_adj hstep)

private lemma productGraph_snd_level_eq_of_inSCC {A : Type*} {H : NonUniformCA A} {k r : ℕ}
    {hr : 0 < r} {f g : (Fin (2 * r + 1) → A) → A} {hH : IsRNUCAWith H r}
    {c : ProductVertex A k r} (hc : InSCC (productGraph H k r hr f g hH) c) : c.2.2 = c.1.2 := by
  obtain ⟨z, hcz, _⟩ := Relation.TransGen.head'_iff.mp (inSCC_iff.mp hc)
  exact ((productGraph_adj H k r hr f g hH c z).mp hcz).1.symm

private lemma cycle_mod_adj {V : Type*} {R : V → V → Prop} {L : ℕ} (hL : 0 < L) {c : V}
    {cyc : ℕ → V} (hcyc : IsWalk R L c c cyc) (t : ℤ) :
    R (cyc (intModFin t L hL).1) (cyc (intModFin (t + 1) L hL).1) := by
  let q := (intModFin t L hL).1
  have hq_lt : q < L := (intModFin t L hL).2
  have hL_pos : (0 : ℤ) < (L : ℤ) := Nat.cast_pos.mpr hL
  have hrem : (q : ℤ) = t % (L : ℤ) := Int.natAbs_of_nonneg (Int.emod_nonneg t hL_pos.ne')
  have hmod1 : (t + 1) % (L : ℤ) = ((q : ℤ) + 1) % (L : ℤ) := by
    rw [show t + 1 = ((q : ℤ) + 1) + (L : ℤ) * (t / (L : ℤ)) by
      have := Int.mul_ediv_add_emod t (L : ℤ); linarith, Int.add_mul_emod_self_left]
  by_cases hql : q + 1 < L
  · have hmod2 : ((q : ℤ) + 1) % (L : ℤ) = (q : ℤ) + 1 := Int.emod_eq_of_lt (by omega) (by omega)
    have hnext : (intModFin (t + 1) L hL).1 = q + 1 := by
      simp only [intModFin_val, hmod1, hmod2]; omega
    rw [hnext]; exact hcyc.2.2 q hq_lt
  · have hmod2 : ((q : ℤ) + 1) % (L : ℤ) = 0 := by
      rw [show (q : ℤ) + 1 = (L : ℤ) by omega, Int.emod_self]
    have hnext : (intModFin (t + 1) L hL).1 = 0 := by simp [intModFin_val, hmod1, hmod2]
    change R (cyc q) (cyc (intModFin (t + 1) L hL).1); rw [hnext, hcyc.1, show q = L - 1 by omega]
    simpa [show L - 1 + 1 = L by omega, hcyc.2.1] using hcyc.2.2 (L - 1) (by omega)
private lemma biInfinite_overlap_window {A : Type*} {r : ℕ} (hr : 0 < r)
    (γ : ℤ → Fin (2 * r) → A) (hov : ∀ j : ℤ, DeBruijnOverlap (γ j) (γ (j + 1))) (j : ℤ) :
    γ j = fun t : Fin (2 * r) ↦ γ (j - (r : ℤ) + (t.1 : ℤ) + (r : ℤ)) ⟨0, by omega⟩ := by
  have hstep : ∀ (n : ℕ) (hn : n < 2 * r) (i : ℤ),
      γ i ⟨n, hn⟩ = γ (i - (r : ℤ) + (n : ℤ) + (r : ℤ)) ⟨0, by omega⟩ := by
    intro n; induction n with
    | zero =>
      intro hn i
      exact (congrArg (fun s ↦ γ s ⟨0, by omega⟩) (by ring : i - (r : ℤ) + 0 + (r : ℤ) = i)).symm
    | succ n ih =>
      intro hn i; rw [deBruijnOverlap_iff.mp (hov i) ⟨n, by omega⟩, ih (by omega) (i + 1)]
      exact congrArg (fun s ↦ γ s ⟨0, by omega⟩) (by push_cast; ring)
  exact funext fun t ↦ hstep t.1 t.2 j
private abbrev HasAcceptingOneEdge {A : Type*} {k r : ℕ} (P : ProductGraph A k r) : Prop :=
  ∃ u v c₁ c₂ : ProductVertex A k r, InSCC P c₁ ∧ InSCC P c₂ ∧
    c₁.1.2.1 = -(k : ℤ) ∧ c₂.1.2.1 = (k : ℤ) + 1 ∧
    Relation.ReflTransGen P.Adj c₁ u ∧ P.Adj u v ∧ P.edgeLabel u v = 1 ∧
    Relation.ReflTransGen P.Adj v c₂
private lemma subset_zeros_iff_no_accepting_one_edge {A : Type*} (H : NonUniformCA A) (k r : ℕ)
    (hr : 0 < r) (f g : (Fin (2 * r + 1) → A) → A) (hH : IsRNUCAWith H r) :
    (∀ (m : ℕ) (w : Fin m → Fin 2),
      (reducedProductGraph (productGraph H k r hr f g hH)).Recognizes w → ∀ i : Fin m, w i = 0) ↔
      ¬ HasAcceptingOneEdge (productGraph H k r hr f g hH) := by
  let P := productGraph H k r hr f g hH
  let D := reducedProductGraph P
  constructor
  · rintro hall ⟨u, v, c₁, c₂, hc₁, hc₂, hc₁_lev, hc₂_lev, hc₁u, huv, hlab1, hvc₂⟩
    obtain ⟨m₁, w₁, hw₁⟩ := exists_walk_of_reflTransGen hc₁u
    obtain ⟨m₂, w₂, hw₂⟩ := exists_walk_of_reflTransGen hvc₂
    let M : ℕ := m₁ + 1 + m₂
    let pNat := bridgeWalk m₁ w₁ w₂
    have hp : IsWalk P.Adj M c₁ c₂ pNat := isWalk_bridge hw₁ huv hw₂
    let p : Fin (M + 1) → P.Vertex := fun t ↦ pNat t.1
    have hc₁_snd := (congrArg Subtype.val (productGraph_snd_level_eq_of_inSCC hc₁)).trans hc₁_lev
    have hc₂_snd := (congrArg Subtype.val (productGraph_snd_level_eq_of_inSCC hc₂)).trans hc₂_lev
    have hacc : D.IsAcceptingPath p := by
      rw [ReducedProductGraph.isAcceptingPath_iff, ReducedProductGraph.isInitial_iff,
        ReducedProductGraph.isFinal_iff]
      dsimp only [p, Fin.val_zero]; rw [hp.1, hp.2.1]
      refine ⟨⟨hc₁_lev, hc₁_snd, (reducedProductGraph_hasVertex P c₁).mpr
          ⟨c₁, c₁, hc₁, hc₁, .refl, .refl⟩⟩,
        ⟨hc₂_lev, hc₂_snd, (reducedProductGraph_hasVertex P c₂).mpr
          ⟨c₂, c₂, hc₂, hc₂, .refl, .refl⟩⟩, fun i ↦ (reducedProductGraph_adj P _ _).mpr
          ⟨c₁, c₂, hc₁, hc₂, ?_, hp.2.2 i.1 i.2, ?_⟩⟩
      · simpa [hp.1] using natWalk_prefix_reflTransGen hp.2.2 (Nat.zero_le i.1) (by omega)
      · simpa [hp.2.1] using natWalk_prefix_reflTransGen hp.2.2 (by omega : i.1 + 1 ≤ M) le_rfl
    let idx : Fin M := ⟨m₁, by omega⟩
    have hzero := hall M (fun i ↦ P.edgeLabel (p i.castSucc) (p i.succ))
      ((ReducedProductGraph.recognizes_iff).mpr ⟨p, hacc, fun _ ↦ rfl⟩) idx
    have hp_u : p idx.castSucc = u := by simp [p, pNat, bridgeWalk, idx, hw₁.2.1]
    have hp_v : p idx.succ = v := by simp [p, pNat, bridgeWalk, idx, hw₂.1]
    rw [hp_u, hp_v, hlab1] at hzero; exact (by decide : (1 : Fin 2) ≠ 0) hzero
  · intro hno m w hrec i
    obtain ⟨p, hacc, hplab⟩ := ReducedProductGraph.recognizes_iff.mp hrec
    obtain ⟨hp0, hpm, hpadj⟩ := ReducedProductGraph.isAcceptingPath_iff.mp hacc
    obtain ⟨hp0_1, _, hhas0⟩ := ReducedProductGraph.isInitial_iff.mp hp0
    obtain ⟨hpm_1, _, hhasm⟩ := ReducedProductGraph.isFinal_iff.mp hpm
    obtain ⟨c₁, _, hc₁, _, hc₁_p0, _⟩ := (reducedProductGraph_hasVertex P _).mp hhas0
    obtain ⟨_, c₂, _, hc₂, _, hpm_c₂⟩ := (reducedProductGraph_hasVertex P _).mp hhasm
    by_contra hne0
    have hwi1 : w i = 1 := (Fin.exists_fin_two.mp ⟨w i, rfl⟩).resolve_left hne0
    let pNat : ℕ → P.Vertex := fun t ↦ p ⟨min t m, by omega⟩
    have hp_step : ∀ j < m, P.Adj (pNat j) (pNat (j + 1)) := fun j hj ↦ by
      obtain ⟨_, _, _, _, _, hstep, _⟩ := (reducedProductGraph_adj P _ _).mp (hpadj ⟨j, hj⟩)
      simp only [pNat, Nat.min_eq_left (by omega : j ≤ m), Nat.min_eq_left (by omega : j + 1 ≤ m)]
      exact hstep
    have hc₁_lev : c₁.1.2.1 = -(k : ℤ) := by
      have := (Finset.mem_Icc.mp c₁.1.2.2).1; have := productGraph_level_le_of_reflTransGen hc₁_p0
      omega
    have hc₂_lev : c₂.1.2.1 = (k : ℤ) + 1 := by
      have := (Finset.mem_Icc.mp c₂.1.2.2).2; have := productGraph_level_le_of_reflTransGen hpm_c₂
      omega
    have hpre := natWalk_prefix_reflTransGen hp_step (Nat.zero_le i.1) (by omega)
    simp only [pNat, Nat.min_eq_left (Nat.zero_le m), Nat.min_eq_left (by omega : i.1 ≤ m)] at hpre
    have hsuf := natWalk_prefix_reflTransGen hp_step (by omega : i.1 + 1 ≤ m) le_rfl
    simp only [pNat, Nat.min_eq_left (by omega : i.1 + 1 ≤ m), Nat.min_eq_left le_rfl] at hsuf
    obtain ⟨_, _, _, _, _, hstep_i, _⟩ := (reducedProductGraph_adj P _ _).mp (hpadj i)
    exact hno ⟨p i.castSucc, p i.succ, c₁, c₂, hc₁, hc₂, hc₁_lev, hc₂_lev, hc₁_p0.trans hpre,
      hstep_i, ((reducedProductGraph_edgeLabel P _ _).symm.trans (hplab i)).trans hwi1,
      hsuf.trans hpm_c₂⟩

/-- Characterization of injectivity for period-`1` `pν`-CA of uniform positive radius `0 < r` via
absence of `1`-labeled edges on paths in `productGraph` from a `-k` SCC to a `k + 1` SCC. -/
theorem injective_iff_productGraph_no_accepting_one_edge {A : Type*} [Finite A]
    (H : NonUniformCA A) (k r : ℕ) (hr : 0 < r) (f g : (Fin (2 * r + 1) → A) → A)
    (hH : IsRNUCAWith H r) (hf : ∀ i : ℤ, (k : ℤ) < i → H.localRule i = ⟨r, f⟩)
    (hg : ∀ i : ℤ, i < -(k : ℤ) → H.localRule i = ⟨r, g⟩) :
    Function.Injective H.globalRule ↔
      ¬ ∃ u v c₁ c₂ : ProductVertex A k r,
        InSCC (productGraph H k r hr f g hH) c₁ ∧ InSCC (productGraph H k r hr f g hH) c₂ ∧
        c₁.1.2.1 = -(k : ℤ) ∧ c₂.1.2.1 = (k : ℤ) + 1 ∧
        Relation.ReflTransGen (productGraph H k r hr f g hH).Adj c₁ u ∧
        (productGraph H k r hr f g hH).Adj u v ∧
        (productGraph H k r hr f g hH).edgeLabel u v = 1 ∧
        Relation.ReflTransGen (productGraph H k r hr f g hH).Adj v c₂ := by
  let P := productGraph H k r hr f g hH
  constructor
  · rintro hInj ⟨u, v, c₁, c₂, hc₁, hc₂, hc₁_lev, hc₂_lev, hc₁u, huv, hlab1, hvc₂⟩
    obtain ⟨L₁, hL₁, cyc₁, hcyc₁⟩ := exists_pos_walk_of_transGen (inSCC_iff.mp hc₁)
    obtain ⟨L₂, hL₂, cyc₂, hcyc₂⟩ := exists_pos_walk_of_transGen (inSCC_iff.mp hc₂)
    obtain ⟨m₁, w₁, hw₁⟩ := exists_walk_of_reflTransGen hc₁u
    obtain ⟨m₂, w₂, hw₂⟩ := exists_walk_of_reflTransGen hvc₂
    let M : ℕ := m₁ + 1 + m₂
    let mid := bridgeWalk m₁ w₁ w₂
    have hmid : IsWalk P.Adj M c₁ c₂ mid := isWalk_bridge hw₁ huv hw₂
    let π : ℤ → P.Vertex := fun s ↦
      if s < 0 then cyc₁ (intModFin s L₁ hL₁).1
      else if s ≤ (M : ℤ) then mid s.toNat else cyc₂ (intModFin (s - (M : ℤ)) L₂ hL₂).1
    have hπ_mid : ∀ t ≤ M, π (t : ℤ) = mid t := fun t ht ↦ by
      simp [π, ite_eq_right (by omega : ¬ ((t : ℤ) < 0)), Int.ofNat_le.mpr ht]
    have hπ0_eq : π 0 = c₁ := (hπ_mid 0 (Nat.zero_le M)).trans hmid.1
    have hπM_eq : π (M : ℤ) = c₂ := (hπ_mid M le_rfl).trans hmid.2.1
    have hπ_adj : ∀ s : ℤ, P.Adj (π s) (π (s + 1)) := fun s ↦ by
      by_cases hs0 : s < 0
      · by_cases hs1 : s + 1 < 0
        · simp only [π, ite_eq_left hs0, ite_eq_left hs1]; exact cycle_mod_adj hL₁ hcyc₁ s
        · obtain rfl : s = -1 := by omega
          have hstep := cycle_mod_adj hL₁ hcyc₁ (-1)
          rw [show (-1 + 1 : ℤ) = 0 by ring,
            show (intModFin 0 L₁ hL₁).1 = 0 by simp [intModFin_val], hcyc₁.1] at hstep
          have hm1 : π (-1) = cyc₁ (intModFin (-1) L₁ hL₁).1 := by
            simp only [π, ite_eq_left (by omega : (-1 : ℤ) < 0)]
          have h0 : π (-1 + 1) = c₁ := (congrArg π (by ring : (-1 + 1 : ℤ) = 0)).trans hπ0_eq
          rwa [hm1, h0]
      · by_cases hsM : s < (M : ℤ)
        · have h1 : π s = mid s.toNat := by
            simpa [Int.toNat_of_nonneg (by omega : 0 ≤ s)] using hπ_mid s.toNat (by omega)
          have h2 : π (s + 1) = mid (s.toNat + 1) := by
            simpa [show ((s.toNat + 1 : ℕ) : ℤ) = s + 1 by omega] using
              hπ_mid (s.toNat + 1) (by omega)
          rw [h1, h2]; exact hmid.2.2 s.toNat (by omega)
        · by_cases hs_eq : s = (M : ℤ)
          · subst hs_eq
            have hstep := cycle_mod_adj hL₂ hcyc₂ 0
            rw [show (intModFin 0 L₂ hL₂).1 = 0 by simp [intModFin_val], zero_add, hcyc₂.1] at hstep
            have hM1 : π ((M : ℤ) + 1) = cyc₂ (intModFin 1 L₂ hL₂).1 := by
              simp only [π, ite_eq_right (by omega : ¬ ((M : ℤ) + 1 < 0)),
                ite_eq_right (by omega : ¬ ((M : ℤ) + 1 ≤ (M : ℤ))), add_sub_cancel_left]
            rwa [hπM_eq, hM1]
          · simp only [π, ite_eq_right hs0, ite_eq_right (by omega : ¬ (s ≤ (M : ℤ))),
              ite_eq_right (by omega : ¬ (s + 1 < 0)),
              ite_eq_right (by omega : ¬ (s + 1 ≤ (M : ℤ))),
              show s + 1 - (M : ℤ) = (s - (M : ℤ)) + 1 by ring]
            exact cycle_mod_adj hL₂ hcyc₂ (s - (M : ℤ))
    have hπ_mono : ∀ a b : ℤ, a ≤ b → (π a).1.2.1 ≤ (π b).1.2.1 := fun a b hab ↦
      productGraph_level_le_of_reflTransGen (reflTransGen_of_int_step π hπ_adj hab)
    have hπ_zero_lev : (π 0).1.2.1 = -(k : ℤ) := hπ0_eq ▸ hc₁_lev
    have hπ_M_lev : (π (M : ℤ)).1.2.1 = (k : ℤ) + 1 := hπM_eq ▸ hc₂_lev
    have hπ_neg : ∀ s : ℤ, s ≤ 0 → (π s).1.2.1 = -(k : ℤ) := fun s hs ↦ by
      rcases eq_or_lt_of_le hs with rfl | hlt; · exact hπ_zero_lev
      simp only [π, ite_eq_left hlt]; let q := (intModFin s L₁ hL₁).1
      have h2 := productGraph_level_le_of_reflTransGen
        (natWalk_prefix_reflTransGen hcyc₁.2.2 (le_of_lt (intModFin s L₁ hL₁).2) le_rfl)
      rw [hcyc₁.2.1, hc₁_lev] at h2
      exact le_antisymm h2 (Finset.mem_Icc.mp (cyc₁ q).1.2.2).1
    let S_neg := (Finset.Iic M).filter fun t : ℕ ↦ (π t).1.2.1 = -(k : ℤ)
    have h0_mem : 0 ∈ S_neg :=
      Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (Nat.zero_le M), hπ_zero_lev⟩
    let n₀ : ℕ := S_neg.max' ⟨0, h0_mem⟩
    have hn₀_mem : n₀ ∈ S_neg := Finset.max'_mem S_neg ⟨0, h0_mem⟩
    have hn₀_le : n₀ ≤ M := Finset.mem_Iic.mp (Finset.mem_filter.mp hn₀_mem).1
    have hn₀_lev : (π n₀).1.2.1 = -(k : ℤ) := (Finset.mem_filter.mp hn₀_mem).2
    have hn₀_lt_M : n₀ < M := by
      by_contra hge; rw [show n₀ = M by omega, hπ_M_lev] at hn₀_lev; omega
    have hn₀_succ_ne : (π ((n₀ : ℤ) + 1)).1.2.1 ≠ -(k : ℤ) := fun heq ↦ by
      have hmem : n₀ + 1 ∈ S_neg := Finset.mem_filter.mpr
        ⟨Finset.mem_Iic.mpr (by omega), by simpa [Nat.cast_add, Nat.cast_one] using heq⟩
      have := Finset.le_max' S_neg (n₀ + 1) hmem; omega
    have hlev_mid : ∀ d : ℕ, d ≤ 2 * k + 1 →
        (π ((n₀ : ℤ) + (d : ℤ))).1.2.1 = -(k : ℤ) + (d : ℤ) := by
      intro d; induction d with
      | zero => intro _; simpa using hn₀_lev
      | succ d ih =>
        intro hd; have ihd := ih (by omega)
        have hstep := ((deBruijnGraph_adj H k r hr f g hH _ _).mp
          ((productGraph_adj H k r hr f g hH _ _).mp (hπ_adj ((n₀ : ℤ) + (d : ℤ)))).2.2.1).2
        rw [show (n₀ : ℤ) + ((d + 1 : ℕ) : ℤ) = (n₀ : ℤ) + (d : ℤ) + 1 by push_cast; ring]
        rcases hstep with ⟨h1, h2⟩ | h12 | ⟨h1, _⟩
        · rcases eq_or_ne d 0 with rfl | _; · exact absurd (by simpa using h2) hn₀_succ_ne
          omega
        · omega
        · omega
    let ρ : ℤ → P.Vertex := fun j ↦ π (j + (n₀ : ℤ) + (k : ℤ))
    have hρ_adj : ∀ j : ℤ, P.Adj (ρ j) (ρ (j + 1)) := fun j ↦ by
      dsimp only [ρ]
      rw [show (j + 1) + (n₀ : ℤ) + (k : ℤ) = (j + (n₀ : ℤ) + (k : ℤ)) + 1 by ring]; exact hπ_adj _
    have hρ_clamp : ∀ j : ℤ, (ρ j).1.2 = clampLevel k j := fun j ↦ by
      apply Subtype.ext; dsimp only [ρ]; simp only [clampLevel_val]
      by_cases hj1 : j ≤ -(k : ℤ)
      · by_cases hpos : j + (n₀ : ℤ) + (k : ℤ) ≤ 0
        · rw [hπ_neg _ hpos]; omega
        · have hlb := (Finset.mem_Icc.mp (π (j + (n₀ : ℤ) + (k : ℤ))).1.2.2).1
          have hub := (hπ_mono (j + (n₀ : ℤ) + (k : ℤ)) (n₀ : ℤ) (by omega)).trans
            (le_of_eq hn₀_lev)
          omega
      · by_cases hj2 : j ≤ (k : ℤ) + 1
        · rw [show j + (n₀ : ℤ) + (k : ℤ) = (n₀ : ℤ) + (((j + (k : ℤ)).toNat : ℕ) : ℤ) by omega,
            hlev_mid (j + (k : ℤ)).toNat (by omega)]; omega
        · have htop : (π ((n₀ : ℤ) + ((2 * k + 1 : ℕ) : ℤ))).1.2.1 = (k : ℤ) + 1 := by
            rw [hlev_mid (2 * k + 1) le_rfl]; omega
          have hmono := hπ_mono ((n₀ : ℤ) + ((2 * k + 1 : ℕ) : ℤ)) (j + (n₀ : ℤ) + (k : ℤ))
            (by push_cast; omega)
          have hub := (Finset.mem_Icc.mp (π (j + (n₀ : ℤ) + (k : ℤ))).1.2.2).2; omega
    let γ₁ : ℤ → Fin (2 * r) → A := fun j ↦ (ρ j).1.1
    let γ₂ : ℤ → Fin (2 * r) → A := fun j ↦ (ρ j).2.1
    have hov₁ : ∀ j : ℤ, DeBruijnOverlap (γ₁ j) (γ₁ (j + 1)) := fun j ↦
      ((deBruijnGraph_adj H k r hr f g hH _ _).mp
        ((productGraph_adj H k r hr f g hH _ _).mp (hρ_adj j)).2.2.1).1
    have hov₂ : ∀ j : ℤ, DeBruijnOverlap (γ₂ j) (γ₂ (j + 1)) := fun j ↦
      ((deBruijnGraph_adj H k r hr f g hH _ _).mp
        ((productGraph_adj H k r hr f g hH _ _).mp (hρ_adj j)).2.2.2.1).1
    let x : ℤ → A := fun m ↦ γ₁ (m + (r : ℤ)) ⟨0, by omega⟩
    let y : ℤ → A := fun m ↦ γ₂ (m + (r : ℤ)) ⟨0, by omega⟩
    have hγ₁ := biInfinite_overlap_window hr γ₁ hov₁
    have hγ₂ := biInfinite_overlap_window hr γ₂ hov₂
    have hHxHy : H.globalRule x = H.globalRule y := funext fun j ↦ by
      have hadj_j := (productGraph_adj H k r hr f g hH _ _).mp (hρ_adj j)
      have h1_c0 : (ρ j).1 = (γ₁ j, clampLevel k j) := Prod.ext rfl (hρ_clamp j)
      have h1_c1 : (ρ (j + 1)).1 = (γ₁ (j + 1), clampLevel k (j + 1)) :=
        Prod.ext rfl (hρ_clamp (j + 1))
      have h2_c0 : (ρ j).2 = (γ₂ j, clampLevel k j) :=
        Prod.ext rfl (hadj_j.1.symm.trans (hρ_clamp j))
      have h2_c1 : (ρ (j + 1)).2 = (γ₂ (j + 1), clampLevel k (j + 1)) :=
        Prod.ext rfl (hadj_j.2.1.symm.trans (hρ_clamp (j + 1)))
      have hl₁ := deBruijnGraph_edgeLabel_clamp H k r hr f g hH hf hg x j (γ₁ j) (γ₁ (j + 1))
        (by rw [hγ₁ j, hγ₁ (j + 1)]; exact glueWord_twoSidedWindow hr x j)
      have hl₂ := deBruijnGraph_edgeLabel_clamp H k r hr f g hH hf hg y j (γ₂ j) (γ₂ (j + 1))
        (by rw [hγ₂ j, hγ₂ (j + 1)]; exact glueWord_twoSidedWindow hr y j)
      have heq_lab := hadj_j.2.2.2.2
      rw [h1_c0, h1_c1, h2_c0, h2_c1, hl₁, hl₂] at heq_lab
      exact congrArg Prod.fst heq_lab
    have hxy_ne : x ≠ y := fun hxy ↦ by
      have hγ_eq : ∀ j : ℤ, γ₁ j = γ₂ j := fun j ↦ by
        rw [hγ₁ j, hγ₂ j]; exact funext fun _ ↦ congrFun hxy _
      let j₀ : ℤ := (m₁ : ℤ) - (n₀ : ℤ) - (k : ℤ)
      have hρ_u : ρ j₀ = u := by
        dsimp only [ρ, j₀]
        rw [show (m₁ : ℤ) - (n₀ : ℤ) - (k : ℤ) + (n₀ : ℤ) + (k : ℤ) = (m₁ : ℤ) by ring,
          hπ_mid m₁ (by omega)]
        simp [mid, bridgeWalk, hw₁.2.1]
      have hρ_v : ρ (j₀ + 1) = v := by
        dsimp only [ρ, j₀]
        rw [show (m₁ : ℤ) - (n₀ : ℤ) - (k : ℤ) + 1 + (n₀ : ℤ) + (k : ℤ) =
          ((m₁ + 1 : ℕ) : ℤ) by push_cast; ring, hπ_mid (m₁ + 1) (by omega)]
        simp [mid, bridgeWalk, hw₂.1]
      exact (productGraph_edgeLabel_eq_one_iff H k r hr f g hH u v).mp hlab1
        ⟨hρ_u ▸ hγ_eq j₀, hρ_v ▸ hγ_eq (j₀ + 1)⟩
    exact hxy_ne (hInj hHxHy)
  · intro hNo x y hHxHy
    by_contra hxy_ne
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : ℤ, x i₀ ≠ y i₀ := by by_contra! hall; exact hxy_ne (funext hall)
    let π : ℤ → P.Vertex := fun j ↦
      (((fun t : Fin (2 * r) ↦ x (j - (r : ℤ) + (t.1 : ℤ))), clampLevel k j),
       ((fun t : Fin (2 * r) ↦ y (j - (r : ℤ) + (t.1 : ℤ))), clampLevel k j))
    have hπ_adj : ∀ j : ℤ, P.Adj (π j) (π (j + 1)) := fun j ↦ by
      rw [productGraph_adj]
      refine ⟨rfl, rfl, deBruijnGraph_adj_window_clamp H k r hr f g hH x j,
        deBruijnGraph_adj_window_clamp H k r hr f g hH y j, ?_⟩
      rw [deBruijnGraph_edgeLabel_clamp H k r hr f g hH hf hg x j _ _
          (glueWord_twoSidedWindow hr x j),
        deBruijnGraph_edgeLabel_clamp H k r hr f g hH hf hg y j _ _
          (glueWord_twoSidedWindow hr y j), hHxHy]
    let B_L : ℤ := min (-(k : ℤ)) i₀
    obtain ⟨t₁, t₂, ht₁₂, hπL⟩ := exists_nat_lt_eq fun t : ℕ ↦ π (B_L - (t : ℤ))
    let B_R : ℤ := max ((k : ℤ) + 1) (i₀ + 1)
    obtain ⟨s₁, s₂, hs₁₂, hπR⟩ := exists_nat_lt_eq fun t : ℕ ↦ π (B_R + (t : ℤ))
    have hc₁_scc : InSCC P (π (B_L - (t₁ : ℤ))) := by
      have h := transGen_of_int_step π hπ_adj (by omega : B_L - (t₂ : ℤ) < B_L - (t₁ : ℤ))
      rwa [hπL.symm, ← inSCC_iff] at h
    have hc₂_scc : InSCC P (π (B_R + (s₁ : ℤ))) := by
      have h := transGen_of_int_step π hπ_adj (by omega : B_R + (s₁ : ℤ) < B_R + (s₂ : ℤ))
      rwa [← hπR, ← inSCC_iff] at h
    have hlab1 : P.edgeLabel (π i₀) (π (i₀ + 1)) = 1 := by
      rw [productGraph_edgeLabel_eq_one_iff]; rintro ⟨huv, _⟩
      have hval := congrFun huv ⟨r, by omega⟩; dsimp only [π] at hval
      rw [show i₀ - (r : ℤ) + (r : ℤ) = i₀ by ring] at hval; exact hi₀ hval
    exact hNo ⟨π i₀, π (i₀ + 1), π (B_L - (t₁ : ℤ)), π (B_R + (s₁ : ℤ)), hc₁_scc, hc₂_scc,
      by dsimp only [π]; simp only [clampLevel_val]; omega,
      by dsimp only [π]; simp only [clampLevel_val]; omega,
      reflTransGen_of_int_step π hπ_adj (by omega), hπ_adj i₀, hlab1,
      reflTransGen_of_int_step π hπ_adj (by omega)⟩

/-- Characterization of injectivity for period-`1` `pν`-CA of uniform positive radius `0 < r` via
the reduced product graph `D`: `H.globalRule` is injective if and only if `L(D) ⊆ 0^*`. -/
theorem injective_iff_reducedProductGraph_subset_zeros {A : Type*} [Finite A]
    (H : NonUniformCA A) (k r : ℕ) (hr : 0 < r)
    (f g : (Fin (2 * r + 1) → A) → A) (hH : IsRNUCAWith H r)
    (hf : ∀ i : ℤ, (k : ℤ) < i → H.localRule i = ⟨r, f⟩)
    (hg : ∀ i : ℤ, i < -(k : ℤ) → H.localRule i = ⟨r, g⟩) :
    Function.Injective H.globalRule ↔
      ∀ (m : ℕ) (w : Fin m → Fin 2),
        (reducedProductGraph (productGraph H k r hr f g hH)).Recognizes w →
          ∀ i : Fin m, w i = 0 :=
  (injective_iff_productGraph_no_accepting_one_edge H k r hr f g hH hf hg).trans
    (subset_zeros_iff_no_accepting_one_edge H k r hr f g hH).symm

/-- Constructive decision procedure for injectivity of a period-`1` `pν`-CA of uniform positive
radius `0 < r`. -/
def decidable_injective_pnuCA_periodOne_of_pos {A : Type u} [Fintype A] [DecidableEq A]
    (H : NonUniformCA A) (k r : ℕ) (hr : 0 < r) (f g : (Fin (2 * r + 1) → A) → A)
    (hH : IsRNUCAWith H r) (hf : ∀ i : ℤ, (k : ℤ) < i → H.localRule i = ⟨r, f⟩)
    (hg : ∀ i : ℤ, i < -(k : ℤ) → H.localRule i = ⟨r, g⟩) :
    Decidable (Function.Injective H.globalRule) :=
  let _ : DecidableEq (Fin (2 * r) → A) := Fintype.decidablePiFintype
  let G := deBruijnGraph H k r hr f g hH
  let _ : DecidableRel (@DeBruijnOverlap A r) := fun _ _ ↦ Fintype.decidableForallFintype
  let _ : DecidableRel G.Adj := fun v₁ v₂ ↦ decidable_of_iff
    (DeBruijnOverlap v₁.1 v₂.1 ∧ ((v₁.2.1 = -(k : ℤ) ∧ v₂.2.1 = -(k : ℤ)) ∨
      v₁.2.1 + 1 = v₂.2.1 ∨ (v₁.2.1 = (k : ℤ) + 1 ∧ v₂.2.1 = (k : ℤ) + 1)))
    (deBruijnGraph_adj H k r hr f g hH v₁ v₂).symm
  let padj : ProductVertex A k r → ProductVertex A k r → Prop := fun x y ↦
    x.1.2 = x.2.2 ∧ y.1.2 = y.2.2 ∧ G.Adj x.1 y.1 ∧ G.Adj x.2 y.2 ∧
      G.edgeLabel x.1 y.1 = G.edgeLabel x.2 y.2
  let _ : DecidableRel padj := fun _ _ ↦ inferInstance
  let _ : DecidableRel (Relation.TransGen padj) := decidableTransGen padj
  let _ : DecidableRel (Relation.ReflTransGen padj) := decidableReflTransGen padj
  have hpadj : (productGraph H k r hr f g hH).Adj = padj :=
    funext fun x ↦ funext fun y ↦ propext (productGraph_adj H k r hr f g hH x y)
  decidable_of_iff
    (¬ ∃ u v c₁ c₂ : ProductVertex A k r, Relation.TransGen padj c₁ c₁ ∧
      Relation.TransGen padj c₂ c₂ ∧ c₁.1.2.1 = -(k : ℤ) ∧ c₂.1.2.1 = (k : ℤ) + 1 ∧
      Relation.ReflTransGen padj c₁ u ∧ padj u v ∧ ¬ (u.1.1 = u.2.1 ∧ v.1.1 = v.2.1) ∧
      Relation.ReflTransGen padj v c₂)
    (by
      rw [injective_iff_productGraph_no_accepting_one_edge H k r hr f g hH hf hg]
      simp only [inSCC_iff, hpadj, productGraph_edgeLabel_eq_one_iff])

/-- Constructive decision procedure for injectivity of any period-`1` `pν`-CA over a finite
alphabet `A` (allowing arbitrary site radii inside `[-k, k]` and arbitrary `r : ℕ`). -/
def decidable_injective_pnuCA_periodOne {A : Type u} [Fintype A] [DecidableEq A]
    (H : NonUniformCA A) (k r : ℕ)
    (f g : Fin 1 → (Fin (2 * r + 1) → A) → A) (hH : IsPNUCAWith H k r 1 f g) :
    Decidable (Function.Injective H.globalRule) :=
  let hspec := padPeriodOneNUCA_spec H k r f g hH
  let _ := decidable_injective_pnuCA_periodOne_of_pos (padPeriodOneNUCA H k r f g hH) k
    (padPeriodOneRadius H k r) (padPeriodOneRadius_pos H k r)
    (padPeriodOneDefaultRule H k r f) (padPeriodOneDefaultRule H k r g)
    hspec.1 hspec.2.1 hspec.2.2.1
  decidable_of_iff (Function.Injective (padPeriodOneNUCA H k r f g hH).globalRule)
    (by rw [hspec.2.2.2])

private lemma padLocalRule_rule_congr {A : Type u} {h₁ h₂ : LocalRule A} {m : ℕ}
    (hr₁ : h₁.radius ≤ m) (hr₂ : h₂.radius ≤ m) (heq : h₁ = h₂) (w : Fin (2 * m + 1) → A) :
    (padLocalRule h₁ m hr₁).rule w = (padLocalRule h₂ m hr₂).rule w := by subst heq; rfl
private def blockEquiv (A : Type u) (m : ℕ) (hm : 0 < m) : (ℤ → A) ≃ (ℤ → Fin m → A) where
  toFun x q j := x (q * (m : ℤ) + (j.1 : ℤ))
  invFun y n := y (n / (m : ℤ)) (intModFin n m hm)
  left_inv x := funext fun n ↦ by
    have hm_pos : (0 : ℤ) < (m : ℤ) := Nat.cast_pos.mpr hm; dsimp only
    rw [intModFin_val, Int.natAbs_of_nonneg (Int.emod_nonneg n hm_pos.ne'),
      mul_comm (n / (m : ℤ)) (m : ℤ), Int.mul_ediv_add_emod n (m : ℤ)]
  right_inv y := funext fun q ↦ funext fun j ↦ by
    have hm_pos : (0 : ℤ) < (m : ℤ) := Nat.cast_pos.mpr hm
    have hj0 : (0 : ℤ) ≤ (j.1 : ℤ) := Int.natCast_nonneg j.1
    have hjlt : (j.1 : ℤ) < (m : ℤ) := Int.ofNat_lt.mpr j.2
    have hdiv : (q * (m : ℤ) + (j.1 : ℤ)) / (m : ℤ) = q := by
      rw [Int.mul_add_ediv_right q (j.1 : ℤ) hm_pos.ne', Int.ediv_eq_zero_of_lt hj0 hjlt, add_zero]
    have hmod : (q * (m : ℤ) + (j.1 : ℤ)) % (m : ℤ) = (j.1 : ℤ) := by
      rw [show q * (m : ℤ) + (j.1 : ℤ) = (j.1 : ℤ) + (m : ℤ) * q by ring,
        Int.add_mul_emod_self_left, Int.emod_eq_of_lt hj0 hjlt]
    dsimp only; rw [hdiv]; congr 1; ext; simp [intModFin_val, hmod]
private def blockWindow {A : Type u} (m : ℕ) (hm : 0 < m)
    (w : Fin (2 * 1 + 1) → (Fin m → A)) (j : Fin m) : Fin (2 * m + 1) → A :=
  fun t ↦ w ⟨(j.1 + t.1) / m, Nat.div_lt_of_lt_mul (by omega)⟩ ⟨(j.1 + t.1) % m, Nat.mod_lt _ hm⟩
private lemma blockWindow_twoSidedWindow {A : Type u} (m : ℕ) (hm : 0 < m)
    (x : ℤ → A) (q : ℤ) (j : Fin m) :
    blockWindow m hm (Dynamics.twoSidedWindow 1 (blockEquiv A m hm x) q) j =
      Dynamics.twoSidedWindow m x (q * (m : ℤ) + (j.1 : ℤ)) := funext fun t ↦ by
  dsimp only [blockWindow, Dynamics.twoSidedWindow_apply, blockEquiv, Equiv.coe_fn_mk]
  have hdivmod : ((((j.1 + t.1) / m : ℕ) : ℤ) * (m : ℤ) + (((j.1 + t.1) % m : ℕ) : ℤ)) =
      (j.1 : ℤ) + (t.1 : ℤ) := by
    exact_mod_cast (mul_comm m ((j.1 + t.1) / m) ▸ Nat.div_add_mod (j.1 + t.1) m)
  refine congrArg x ?_
  have h1 : (q - ((1 : ℕ) : ℤ) + (((j.1 + t.1) / m : ℕ) : ℤ)) * (m : ℤ) +
      (((j.1 + t.1) % m : ℕ) : ℤ) = (q - 1) * (m : ℤ) +
        (((((j.1 + t.1) / m : ℕ) : ℤ) * (m : ℤ) + (((j.1 + t.1) % m : ℕ) : ℤ))) := by ring
  rw [h1, hdivmod]; ring
private def pnuCABlockStride {A : Type u} (H : NonUniformCA A) (k r p : ℕ) : ℕ :=
  Nat.lcm p (max 1 (max r ((Finset.Icc (-(k : ℤ)) (k : ℤ)).sup fun i ↦ (H.localRule i).radius)))
private lemma pnuCABlockStride_pos {A : Type u} (H : NonUniformCA A) (k r p : ℕ) (hp : 0 < p) :
    0 < pnuCABlockStride H k r p := Nat.lcm_pos hp (by omega)
private lemma pnuCABlockStride_r_le {A : Type u} (H : NonUniformCA A) (k r p : ℕ) (hp : 0 < p) :
    r ≤ pnuCABlockStride H k r p := by
  have := Nat.le_of_dvd (pnuCABlockStride_pos H k r p hp) (Nat.dvd_lcm_right p _); omega
private lemma pnuCABlockStride_rad_le {A : Type u} (H : NonUniformCA A) (k r p : ℕ)
    (f g : Fin p → (Fin (2 * r + 1) → A) → A) (hH : IsPNUCAWith H k r p f g) (i : ℤ) :
    (H.localRule i).radius ≤ pnuCABlockStride H k r p := by
  obtain ⟨hp, hf, hg⟩ := hH
  have hm_ge := Nat.le_of_dvd (pnuCABlockStride_pos H k r p hp) (Nat.dvd_lcm_right p _)
  by_cases hi : i ∈ Finset.Icc (-(k : ℤ)) (k : ℤ)
  · have hle := Finset.le_sup (f := fun j ↦ (H.localRule j).radius) hi; omega
  · rw [Finset.mem_Icc, not_and, not_le] at hi
    rcases lt_or_ge i (-(k : ℤ)) with hlt | hge
    · rw [hg i hlt]; dsimp only; omega
    · rw [hf i (hi hge)]; dsimp only; omega
private def pnuCABlockNUCA {A : Type u} (H : NonUniformCA A) (k r p : ℕ)
    (f g : Fin p → (Fin (2 * r + 1) → A) → A) (hH : IsPNUCAWith H k r p f g) :
    NonUniformCA (Fin (pnuCABlockStride H k r p) → A) :=
  let m := pnuCABlockStride H k r p
  have hm : 0 < m := pnuCABlockStride_pos H k r p (let ⟨hp, _⟩ := hH; hp)
  ⟨fun q ↦ ⟨1, fun w j ↦ (padLocalRule (H.localRule (q * (m : ℤ) + (j.1 : ℤ))) m
    (pnuCABlockStride_rad_le H k r p f g hH _)).rule (blockWindow m hm w j)⟩⟩
private def pnuCABlockTailRule {A : Type u} (H : NonUniformCA A) (k r p : ℕ)
    (hp : 0 < p) (τ : Fin p → (Fin (2 * r + 1) → A) → A) :
    (Fin (2 * 1 + 1) → (Fin (pnuCABlockStride H k r p) → A)) →
      (Fin (pnuCABlockStride H k r p) → A) :=
  fun w j ↦ (padLocalRule ⟨r, τ (intModFin (j.1 : ℤ) p hp)⟩ (pnuCABlockStride H k r p)
    (pnuCABlockStride_r_le H k r p hp)).rule
      (blockWindow (pnuCABlockStride H k r p) (pnuCABlockStride_pos H k r p hp) w j)
private lemma pnuCABlockNUCA_spec {A : Type u} (H : NonUniformCA A) (k r p : ℕ)
    (f g : Fin p → (Fin (2 * r + 1) → A) → A) (hH : IsPNUCAWith H k r p f g) (hp : 0 < p) :
    IsRNUCAWith (pnuCABlockNUCA H k r p f g hH) 1 ∧
      (∀ q : ℤ, ((k + 1 : ℕ) : ℤ) < q →
        (pnuCABlockNUCA H k r p f g hH).localRule q = ⟨1, pnuCABlockTailRule H k r p hp f⟩) ∧
      (∀ q : ℤ, q < -((k + 1 : ℕ) : ℤ) →
        (pnuCABlockNUCA H k r p f g hH).localRule q = ⟨1, pnuCABlockTailRule H k r p hp g⟩) ∧
      H.globalRule = ⇑(blockEquiv A (pnuCABlockStride H k r p)
          (pnuCABlockStride_pos H k r p hp)).symm ∘ (pnuCABlockNUCA H k r p f g hH).globalRule ∘
        ⇑(blockEquiv A (pnuCABlockStride H k r p) (pnuCABlockStride_pos H k r p hp)) := by
  have ⟨_, hf, hg⟩ := hH
  let m := pnuCABlockStride H k r p
  have hm : 0 < m := pnuCABlockStride_pos H k r p hp
  have hpm : p ∣ m := Nat.dvd_lcm_left p _
  have hm1 : (1 : ℤ) ≤ (m : ℤ) := Int.ofNat_le.mpr hm
  have htail : ∀ (q : ℤ) (τ : Fin p → (Fin (2 * r + 1) → A) → A),
      (∀ j : Fin m, H.localRule (q * (m : ℤ) + (j.1 : ℤ)) =
        ⟨r, τ (intModFin (q * (m : ℤ) + (j.1 : ℤ)) p hp)⟩) →
      (pnuCABlockNUCA H k r p f g hH).localRule q = ⟨1, pnuCABlockTailRule H k r p hp τ⟩ :=
    fun q τ hloc ↦ by
      ext; · rfl
      refine heq_of_eq (funext fun w ↦ funext fun j ↦ ?_)
      exact padLocalRule_rule_congr (pnuCABlockStride_rad_le H k r p f g hH _)
        (pnuCABlockStride_r_le H k r p hp)
        ((hloc j).trans (by rw [intModFin_mul_add hp hpm q (j.1 : ℤ)])) _
  refine ⟨fun _ ↦ rfl, fun q hq ↦ htail q f fun j ↦ hf _ ?_, fun q hq ↦ htail q g fun j ↦ hg _ ?_,
    funext fun x ↦ (blockEquiv A m hm).eq_symm_apply.mpr (funext fun q ↦ funext fun j ↦ ?_)⟩
  · have hq1 : (k : ℤ) + 2 ≤ q := by omega
    have : (k : ℤ) + 2 ≤ q * (m : ℤ) := by nlinarith
    omega
  · have hq1 : q + 1 ≤ -((k : ℤ) + 1) := by omega
    have : (q + 1) * (m : ℤ) ≤ -((k : ℤ) + 1) := by nlinarith
    have : (j.1 : ℤ) < (m : ℤ) := Int.ofNat_lt.mpr j.2; linarith
  · dsimp only [Function.comp_apply, blockEquiv, Equiv.coe_fn_mk, pnuCABlockNUCA]
    rw [NonUniformCA.globalRule_apply]
    exact (padLocalRule_apply (H.localRule (q * (m : ℤ) + (j.1 : ℤ))) m
      (pnuCABlockStride_rad_le H k r p f g hH _) x (q * (m : ℤ) + (j.1 : ℤ))).symm.trans
      (congrArg _ (blockWindow_twoSidedWindow m hm x q j).symm)

/-- Constructive decision procedure for surjectivity of any spatially periodic non-uniform cellular
automaton (`pν`-CA) over a finite alphabet `A`. -/
def decidable_surjective_pnuCA {A : Type u} [Fintype A] [DecidableEq A]
    (H : NonUniformCA A) (k r p : ℕ) (f g : Fin p → (Fin (2 * r + 1) → A) → A)
    (hH : IsPNUCAWith H k r p f g) : Decidable (Function.Surjective H.globalRule) :=
  have hp : 0 < p := let ⟨hp, _⟩ := hH; hp
  let H' := pnuCABlockNUCA H k r p f g hH
  have hspec := pnuCABlockNUCA_spec H k r p f g hH hp
  let _ := decidable_surjective_pnuCA_periodOne_of_pos H' (k + 1) 1 Nat.one_pos
    (pnuCABlockTailRule H k r p hp f) (pnuCABlockTailRule H k r p hp g)
    hspec.1 hspec.2.1 hspec.2.2.1
  decidable_of_iff (Function.Surjective H'.globalRule)
    (by rw [hspec.2.2.2, Equiv.comp_surjective, Equiv.surjective_comp])

/-- Constructive decision procedure for injectivity of any spatially periodic non-uniform cellular
automaton (`pν`-CA) over a finite alphabet `A`. -/
def decidable_injective_pnuCA {A : Type u} [Fintype A] [DecidableEq A]
    (H : NonUniformCA A) (k r p : ℕ) (f g : Fin p → (Fin (2 * r + 1) → A) → A)
    (hH : IsPNUCAWith H k r p f g) : Decidable (Function.Injective H.globalRule) :=
  have hp : 0 < p := let ⟨hp, _⟩ := hH; hp
  let H' := pnuCABlockNUCA H k r p f g hH
  have hspec := pnuCABlockNUCA_spec H k r p f g hH hp
  let _ := decidable_injective_pnuCA_periodOne_of_pos H' (k + 1) 1 Nat.one_pos
    (pnuCABlockTailRule H k r p hp f) (pnuCABlockTailRule H k r p hp g)
    hspec.1 hspec.2.1 hspec.2.2.1
  decidable_of_iff (Function.Injective H'.globalRule)
    (by rw [hspec.2.2.2, Equiv.comp_injective, Equiv.injective_comp])

end InjectivityAndGeneralDecidability
end Papers.arxiv_1107_5228
end
