/-
Copyright (c) 2026 Farzan Ahmed Hossain. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Farzan Ahmed Hossain
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos Martinez-Ranero, "Well-quasi-ordering
   Aronszajn lines", Fund. Math. 213 (2011), 197-211, DOI:
   https://doi.org/10.4064/fm213-3-1. Original paper copyright (c) the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Mathlib.Order.Category.LinOrd
public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.ALineBasic
import Mathlib.Algebra.Order.Group.Indicator
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Combinatorics of lexicographic sums over Aronszajn-type index sets

Order-theoretic ZFC tools for [MR] Section 4, independent of the fixed Countryman line `C`:

* `emb_sigma_of_subsingleton`, `emb_regroup`, `emb_fiber_sigma`: regrouping an indexed sum
  `∑_{i∈I} A_i` along a monotone map `π : I → J` (associativity of sums);
* `exists_regroup`: if `I` has no uncountable real-type suborder and `Y ⊆ I` is countable,
  there is a monotone `π : I → ℝ` with countable range whose fibres through points of `Y` are
  singletons. This replaces [MR]'s "since `C` does not contain uncountable real types we have
  `|{[a] : a ∈ C ∖ X}| = ω`" (proof of Lemma 4.7, successor case);
* `exists_countable_cofinal`, `exists_countable_coinitial`: every subset of an order with no
  `ω₁` (resp. `ω₁*`) has a countable cofinal (resp. coinitial) subset ([MR]: "`[a]` has
  countable cofinality and coinitiality");
* `sigma_normalize`: a suborder of `∑_{j∈J} F_j` is bi-embeddable with `∑_{j∈J} G_j`, where each
  `G_j` is a suborder of both `F_j` and `A`;
* `emb_sigma_of_gaps`: the embedding argument of [MR] Lemma 4.7, limit case, last paragraph,
  in a form that needs neither Fact 3.9 nor dense labellings;
* `exists_fiber_of_emb`: the key step of the incomparability of `D^+_α` and `D^-_α`;
* `lab`, `block_hit`, `convex_hit`: labellings of `B × (B × ℕ)` in which every block and every
  uncountable convex set carries every label (used to define `D^±_α`).

## Main declarations

All names are in the namespace `Papers.martinez_ranero_wqo_aronszajn_lines_2011`.

- `exists_regroup`, `exists_countable_cofinal`, `sigma_normalize`, `emb_sigma_of_gaps`,
  `exists_fiber_of_emb`, `convex_hit`.

## References

- C. Martinez-Ranero, *Well-quasi-ordering Aronszajn lines*, Fund. Math. 213 (2011), 197–211,
  DOI: 10.4064/fm213-3-1, Section 4 (proof of Lemma 4.7).
-/

public section

universe u v w x y

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011

open Cardinal OrderDual PaperLib.Order.Laver

/-- The first uncountable ordinal `ω₁`, as a well-ordered type in universe `u`. -/
abbrev Omega1 : Type u := (Cardinal.aleph.{u} 1).ord.ToType

/-- The strict order of a lexicographic product, componentwise. -/
theorem lex_lt_iff {A : Type u} {B : Type v} [LinearOrder A] [LinearOrder B] {a a' : A}
    {b b' : B} : toLex (a, b) < toLex (a', b') ↔ a < a' ∨ a = a' ∧ b < b' :=
  Prod.Lex.toLex_lt_toLex

section SigmaHelpers

variable {I : Type u} [LinearOrder I] {A : I → Type v} [∀ i, LinearOrder (A i)]

/-- The component of an element of `Σₗ i, A i` lying in a known block `l`. -/
@[expose] def sget (l : I) (x : Σₗ i, A i) (h : (ofLex x).1 = l) : A l := h ▸ (ofLex x).2

/-- `sget` is strictly monotone. -/
theorem sget_lt {l : I} {x y : Σₗ i, A i} (hx : (ofLex x).1 = l) (hy : (ofLex y).1 = l)
    (hxy : x < y) : sget l x hx < sget l y hy := by
  rcases x with ⟨j, a⟩
  rcases y with ⟨k, b⟩
  change j = l at hx
  change k = l at hy
  subst hx; subst hy
  rcases hxy with ⟨_, _, h⟩ | ⟨_, _, h⟩
  · exact absurd h (lt_irrefl _)
  · exact h

/-- The block index is monotone along `<`. -/
private theorem sigma_fst_le_of_lt {x y : Σₗ i, A i} (h : x < y) : (ofLex x).1 ≤ (ofLex y).1 := by
  rcases x with ⟨j, a⟩
  rcases y with ⟨k, b⟩
  rcases h with ⟨_, _, h⟩ | ⟨_, _, h⟩
  · exact h.le
  · exact le_rfl

/-- The block index is monotone. -/
theorem sigma_fst_le_of_le {x y : Σₗ i, A i} (h : x ≤ y) : (ofLex x).1 ≤ (ofLex y).1 := by
  rcases h.lt_or_eq with h | rfl
  · exact sigma_fst_le_of_lt h
  · exact le_rfl

/-- Elements of strictly smaller blocks are smaller. -/
theorem sigma_lt_of_fst_lt {x y : Σₗ i, A i} (h : (ofLex x).1 < (ofLex y).1) : x < y := by
  rcases x with ⟨j, a⟩
  rcases y with ⟨k, b⟩
  exact Sigma.Lex.left _ _ h

end SigmaHelpers

section Sigma

variable {I : Type u} [LinearOrder I]

/-- A sum over a subsingleton index set embeds into its unique summand. -/
theorem emb_sigma_of_subsingleton {A : I → Type v} [∀ i, LinearOrder (A i)] (i₀ : I)
    (h : ∀ i, i = i₀) : Emb (Σₗ i, A i) (A i₀) :=
  Emb.ofStrictMono (fun x ↦ sget i₀ x (h _)) fun _ _ hxy ↦ sget_lt _ _ hxy

/-- **Regrouping** a sum along a monotone map (one half of associativity). -/
theorem emb_regroup {J : Type w} [LinearOrder J] (π : I → J) (hπ : Monotone π)
    (A : I → Type v) [∀ i, LinearOrder (A i)] :
    Emb (Σₗ i, A i) (Σₗ j : J, Σₗ i : {i // π i = j}, A i.1) := by
  let F : ∀ (l : J) (i : I), π i = l → A i → Σₗ j : J, Σₗ k : {k // π k = j}, A k.1 :=
    fun l i h a ↦ toLex ⟨l, toLex ⟨⟨i, h⟩, a⟩⟩
  have hF : ∀ l l' i (h : π i = l) (h' : π i = l') a, F l i h a = F l' i h' a := by
    intro l l' i h h' a; subst h; subst h'; rfl
  refine Emb.ofStrictMono (fun x ↦ F (π (ofLex x).1) (ofLex x).1 rfl (ofLex x).2) ?_
  rintro ⟨i, a⟩ ⟨i', a'⟩ (⟨_, _, h⟩ | ⟨_, _, h⟩)
  · rcases (hπ h.le).lt_or_eq with hlt | heq
    · exact Sigma.Lex.left _ _ hlt
    · change F (π i) i rfl a < F (π i') i' rfl a'
      rw [hF (π i) (π i') i rfl heq a]
      exact Sigma.Lex.right _ _ (Sigma.Lex.left _ _ h)
  · exact Sigma.Lex.right _ _ (Sigma.Lex.right _ _ h)

/-- An order embeds into the sum of the fibres of a monotone map. -/
theorem emb_fiber_sigma {J : Type w} [LinearOrder J] (π : I → J) (hπ : Monotone π) :
    Emb I (Σₗ j : J, {i // π i = j}) := by
  let F : ∀ (l : J) (i : I), π i = l → Σₗ j : J, {k // π k = j} :=
    fun l i h ↦ toLex ⟨l, ⟨i, h⟩⟩
  have hF : ∀ l l' i (h : π i = l) (h' : π i = l'), F l i h = F l' i h' := by
    intro l l' i h h'; subst h; subst h'; rfl
  refine Emb.ofStrictMono (fun i ↦ F (π i) i rfl) fun i i' h ↦ ?_
  rcases (hπ h.le).lt_or_eq with hlt | heq
  · exact Sigma.Lex.left _ _ hlt
  · change F (π i) i rfl < F (π i') i' rfl
    rw [hF (π i) (π i') i rfl heq]
    exact Sigma.Lex.right _ _ h

/-- `X × 1 ⪯ X`. -/
theorem emb_lex_punit {X : Type u} [LinearOrder X] : Emb (X ×ₗ PUnit.{v + 1}) X :=
  Emb.ofStrictMono (fun p ↦ (ofLex p).1) fun p q hpq ↦ by
    obtain ⟨a, ⟨⟩⟩ := p; obtain ⟨b, ⟨⟩⟩ := q
    rcases lex_lt_iff.mp hpq with h | ⟨_, h⟩
    · exact h
    · exact absurd h (lt_irrefl _)

/-- `B × ∑_{m∈M} P_m ⪯ ∑_{q ∈ B × M} P_{q.2}` (in fact an isomorphism). -/
theorem emb_lex_sigma_assoc {B : Type w} [LinearOrder B] {M : Type u} [LinearOrder M]
    {P : M → Type v} [∀ m, LinearOrder (P m)] :
    Emb (B ×ₗ (Σₗ m, P m)) (Σₗ q : B ×ₗ M, P (ofLex q).2) := by
  refine Emb.ofStrictMono (fun p ↦ toLex (⟨toLex ((ofLex p).1, (ofLex (ofLex p).2).1),
    (ofLex (ofLex p).2).2⟩ : Σ q : B ×ₗ M, P (ofLex q).2)) ?_
  rintro ⟨b, ⟨m, x⟩⟩ ⟨b', ⟨m', x'⟩⟩ h
  rcases lex_lt_iff.mp h with h1 | ⟨rfl, h2⟩
  · exact Sigma.Lex.left _ _ (lex_lt_iff.mpr (Or.inl h1))
  · have h3 : Sigma.Lex (· < ·) (fun _ ↦ (· < ·)) (⟨m, x⟩ : Σ m, P m) ⟨m', x'⟩ := h2
    rcases h3 with ⟨_, _, h4⟩ | ⟨_, _, h4⟩
    · exact Sigma.Lex.left _ _ (lex_lt_iff.mpr (Or.inr ⟨rfl, h4⟩))
    · exact Sigma.Lex.right _ _ (by assumption)

end Sigma

/-! ### Regrouping along a countable set -/

section Regroup

variable {I : Type u} [LinearOrder I]

/-- **Regrouping along a countable set.** If `I` has no uncountable real-type suborder and
`Y ⊆ I` is countable, there is a monotone `π : I → ℝ` with countable range such that every
fibre through a point of `Y` is a singleton. -/
theorem exists_regroup (hreal : ∀ S : Set I, Emb S ℝ → S.Countable) (Y : Set I)
    (hY : Y.Countable) :
    ∃ π : I → ℝ, Monotone π ∧ (Set.range π).Countable ∧ ∀ y ∈ Y, ∀ i, π i = π y → i = y := by
  obtain ⟨e, he⟩ := Set.countable_iff_exists_injective.mp hY
  let w : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) ^ n
  have hw : Summable w := summable_geometric_two
  have hw0 : ∀ n, 0 ≤ w n := fun n ↦ by positivity
  let T : I → Set ℕ := fun r ↦ {n | ∃ d : Y, e d = n ∧ (d : I) < r}
  let T' : I → Set ℕ := fun r ↦ {n | ∃ d : Y, e d = n ∧ (d : I) ≤ r}
  let φ : Set ℕ → ℝ := fun S ↦ ∑' n, S.indicator w n
  have hsum : ∀ S : Set ℕ, Summable (S.indicator w) := fun S ↦ hw.indicator _
  have φmono : ∀ S S' : Set ℕ, S ⊆ S' → φ S ≤ φ S' := fun S S' hSS' ↦
    Summable.tsum_le_tsum (fun n ↦ Set.indicator_le_indicator_of_subset hSS' hw0 n)
      (hsum _) (hsum _)
  have φlt : ∀ S S' : Set ℕ, S ⊆ S' → ∀ n, n ∉ S → n ∈ S' → φ S < φ S' := by
    intro S S' hSS' n hn hn'
    refine Summable.tsum_lt_tsum (i := n)
      (fun k ↦ Set.indicator_le_indicator_of_subset hSS' hw0 k) ?_ (hsum _) (hsum _)
    rw [Set.indicator_of_notMem hn, Set.indicator_of_mem hn']
    positivity
  have hT : Monotone T := fun r r' h n ⟨d, hd, hd'⟩ ↦ ⟨d, hd, lt_of_lt_of_le hd' h⟩
  have hT' : Monotone T' := fun r r' h n ⟨d, hd, hd'⟩ ↦ ⟨d, hd, le_trans hd' h⟩
  let π : I → ℝ := fun r ↦ φ (T r) + φ (T' r)
  have hπ : Monotone π := fun r r' h ↦
    add_le_add (φmono _ _ (hT h)) (φmono _ _ (hT' h))
  refine ⟨π, hπ, ?_, ?_⟩
  · -- countable range: a set of representatives is a real type
    let σ : Set.range π → I := fun v ↦ Classical.choose v.2
    have hσ : ∀ v, π (σ v) = v := fun v ↦ Classical.choose_spec v.2
    have hR : (Set.range σ).Countable := by
      refine hreal _ (Emb.ofStrictMono (fun r : Set.range σ ↦ π r) fun r r' hrr' ↦ ?_)
      obtain ⟨v, hv⟩ := r.2
      obtain ⟨v', hv'⟩ := r'.2
      refine lt_of_le_of_ne (hπ hrr'.le) fun heq ↦ ?_
      have : v = v' := by
        apply Subtype.ext
        rw [← hσ v, ← hσ v', hv, hv']
        exact heq
      subst this
      exact (ne_of_lt hrr') (Subtype.ext (hv.symm.trans hv'))
    refine (hR.image π).mono ?_
    rintro _ ⟨r, rfl⟩
    exact ⟨σ ⟨π r, r, rfl⟩, ⟨_, rfl⟩, hσ _⟩
  · intro y hy i hiy
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have h1 : φ (T i) ≤ φ (T y) := φmono _ _ (hT hlt.le)
      have h2 : φ (T' i) < φ (T' y) := φlt _ _ (hT' hlt.le) (e ⟨y, hy⟩)
        (fun ⟨d, hd, hd'⟩ ↦ by
          have := he hd; subst this; exact absurd hd' (not_le.mpr hlt))
        ⟨⟨y, hy⟩, rfl, le_rfl⟩
      have : π i < π y := add_lt_add_of_le_of_lt h1 h2
      exact absurd hiy (ne_of_lt this)
    · have h1 : φ (T y) < φ (T i) := φlt _ _ (hT hlt.le) (e ⟨y, hy⟩)
        (fun ⟨d, hd, hd'⟩ ↦ by
          have := he hd; subst this; exact lt_irrefl _ hd')
        ⟨⟨y, hy⟩, rfl, hlt⟩
      have h2 : φ (T' y) ≤ φ (T' i) := φmono _ _ (hT' hlt.le)
      have : π y < π i := add_lt_add_of_lt_of_le h1 h2
      exact absurd hiy (ne_of_gt this)

end Regroup

/-! ### Countable cofinal subsets -/

section Cofinal

variable {I : Type u} [LinearOrder I]

/-- In an order without a copy of `ω₁`, every subset has a countable cofinal subset. -/
theorem exists_countable_cofinal (h1 : ¬ Emb Omega1.{u} I) (S : Set I) :
    ∃ T ⊆ S, T.Countable ∧ ∀ s ∈ S, ∃ t ∈ T, s ≤ t := by
  classical
  let r : I → I → Prop := WellOrderingRel
  have hwf : WellFounded r := WellOrderingRel.isWellOrder.wf
  let T : Set I := {x | x ∈ S ∧ ∀ y ∈ S, r y x → y < x}
  refine ⟨T, fun x hx ↦ hx.1, ?_, ?_⟩
  · by_contra hT
    have hlt : ∀ x y : T, x < y → r x y := by
      intro x y hxy
      rcases trichotomous_of r x.1 y.1 with h | h | h
      · exact h
      · exact absurd (Subtype.ext h ▸ hxy) (lt_irrefl _)
      · exact absurd (y.2.2 x.1 x.2.1 |> fun _ ↦ x.2.2 y.1 y.2.1 h) (not_lt.mpr hxy.le)
    have : WellFoundedLT T :=
      Subrelation.wf (fun {x y} h ↦ hlt x y h) (InvImage.wf (fun x : T ↦ x.1) hwf)
    have hT' : ¬ Countable T := by rwa [Set.countable_coe_iff]
    exact h1 (Emb.trans (nonempty_omega1_orderEmbedding_of_wellFoundedLT T hT')
      ⟨OrderEmbedding.subtype _⟩)
  · intro s hs
    have hne : {x | x ∈ S ∧ s ≤ x}.Nonempty := ⟨s, hs, le_rfl⟩
    let x := hwf.min _ hne
    have hx : x ∈ S ∧ s ≤ x := hwf.min_mem _ hne
    refine ⟨x, ⟨hx.1, fun y hy hyx ↦ ?_⟩, hx.2⟩
    by_contra hcon
    exact hwf.not_lt_min _
      (show y ∈ {x | x ∈ S ∧ s ≤ x} from ⟨hy, hx.2.trans (not_lt.mp hcon)⟩) hyx

/-- In an order without a copy of `ω₁*`, every subset has a countable coinitial subset. -/
theorem exists_countable_coinitial (h1 : ¬ Emb (Omega1.{u})ᵒᵈ I) (S : Set I) :
    ∃ T ⊆ S, T.Countable ∧ ∀ s ∈ S, ∃ t ∈ T, t ≤ s := by
  have h1' : ¬ Emb Omega1.{u} Iᵒᵈ := fun h ↦ h1 (emb_dual_right.mp h)
  obtain ⟨T, hTS, hT, hcof⟩ := exists_countable_cofinal h1' (ofDual ⁻¹' S)
  refine ⟨toDual ⁻¹' T, hTS, hT.preimage toDual.injective, fun s hs ↦ ?_⟩
  obtain ⟨t, ht, hst⟩ := hcof (toDual s) hs
  exact ⟨ofDual t, ht, hst⟩

end Cofinal

/-! ### Normal form of suborders of sums -/

/-- **Suborders of sums.** If `A ↪o ∑_{j∈J} F_j`, then `A ≡ ∑_{j∈J} G_j` where
`G_j = {a | a lands in block j}` is a suborder both of `A` and of `F_j`. -/
theorem sigma_normalize {J : Type u} [LinearOrder J] {F : J → Type v} [∀ j, LinearOrder (F j)]
    {A : Type w} [LinearOrder A] (f : A ↪o Σₗ j, F j) :
    (∀ j, Emb {a : A // (ofLex (f a)).1 = j} (F j)) ∧
    Equi A (Σₗ j, {a : A // (ofLex (f a)).1 = j}) := by
  refine ⟨fun j ↦ Emb.ofStrictMono (fun a ↦ sget j (f a.1) a.2) fun a b hab ↦
    sget_lt _ _ (f.strictMono hab), ?_, ?_⟩
  · exact emb_fiber_sigma (fun a ↦ (ofLex (f a)).1) fun a b hab ↦
      sigma_fst_le_of_le (f.monotone hab)
  · refine Emb.ofStrictMono (fun p ↦ (ofLex p).2.1) ?_
    rintro ⟨j, ⟨a, ha⟩⟩ ⟨j', ⟨a', ha'⟩⟩ (⟨_, _, h⟩ | ⟨_, _, h⟩)
    · change a < a'
      by_contra hc
      have := sigma_fst_le_of_le (f.monotone (not_lt.mp hc))
      rw [ha, ha'] at this
      exact absurd h (not_lt.mpr this)
    · exact h

/-! ### Uncountable sets minus their end-points -/

/-- Removing (at most) the least and the greatest element from an uncountable set leaves an
uncountable set. -/
private theorem not_countable_interior {X : Type u} [LinearOrder X] {S : Set X}
    (hS : ¬ S.Countable) : ¬ {s | s ∈ S ∧ (∃ s₁ ∈ S, s₁ < s) ∧ ∃ s₂ ∈ S, s < s₂}.Countable := by
  intro hc
  apply hS
  have h1 : ({s | s ∈ S ∧ ∀ t ∈ S, s ≤ t} : Set X).Subsingleton :=
    fun a ha b hb ↦ le_antisymm (ha.2 b hb.1) (hb.2 a ha.1)
  have h2 : ({s | s ∈ S ∧ ∀ t ∈ S, t ≤ s} : Set X).Subsingleton :=
    fun a ha b hb ↦ le_antisymm (hb.2 a ha.1) (ha.2 b hb.1)
  refine ((hc.union h1.countable).union h2.countable).mono fun s hs ↦ ?_
  by_cases hA : ∃ s₁ ∈ S, s₁ < s
  · by_cases hB : ∃ s₂ ∈ S, s < s₂
    · exact Or.inl (Or.inl ⟨hs, hA, hB⟩)
    · push Not at hB
      exact Or.inr ⟨hs, hB⟩
  · push Not at hA
    exact Or.inl (Or.inr ⟨hs, hA⟩)

/-! ### Embedding a sum into a sum with uncountably many "big gaps" -/

section Gaps

variable {B : Type w} [LinearOrder B] {M : Type x} [LinearOrder M] {P : M → Type v}
  [∀ m, LinearOrder (P m)] {I : Type u} [LinearOrder I] {A : I → Type y} [∀ i, LinearOrder (A i)]

/-- **Embedding through gaps** ([MR] Lemma 4.7, limit case, last paragraph; repaired). Let
`M ⪯ B` and let `Z ⊆ I` contain a copy of `B × 2`. If between any two points `z < z'` of `Z`
every summand `P_m` embeds into some `A_i` with `z ≤ i ≤ z'`, then `∑_M P ⪯ ∑_I A`.
The copy of `B × 2` provides, for each `m`, a pair `z_m < z'_m` of points of `Z`, and the
intervals `[z_m, z'_m]` are pairwise disjoint and ordered like `M`. No use of Fact 3.9 or of
dense labellings is needed. -/
theorem emb_sigma_of_gaps (k : M ↪o B) (Z : Set I) (ψ : B ×ₗ Bool ↪o Z)
    (hgap : ∀ z z' : I, z ∈ Z → z' ∈ Z → z < z' → ∀ m, ∃ i, z ≤ i ∧ i ≤ z' ∧ Emb (P m) (A i)) :
    Emb (Σₗ m, P m) (Σₗ i, A i) := by
  have hz : ∀ m, ((ψ (toLex (k m, false)) : I) < ψ (toLex (k m, true))) := fun m ↦
    ψ.strictMono (lex_lt_iff.mpr (Or.inr ⟨rfl, Bool.false_lt_true⟩))
  choose ι hι1 hι2 hι3 using fun m ↦ hgap _ _ (ψ _).2 (ψ _).2 (hz m) m
  have hmono : StrictMono ι := by
    intro m m' hmm'
    have : ((ψ (toLex (k m, true)) : I) < ψ (toLex (k m', false))) :=
      ψ.strictMono (lex_lt_iff.mpr (Or.inl (k.strictMono hmm')))
    exact lt_of_le_of_lt (hι2 m) (lt_of_lt_of_le this (hι1 m'))
  exact emb_sigma_map (OrderEmbedding.ofStrictMono ι hmono) hι3

end Gaps

/-! ### Embeddings between sums over incomparable index sets -/

section Fiber

variable {M : Type u} [LinearOrder M] {N : Type w} [LinearOrder N]
  {P : M → Type v} [∀ m, LinearOrder (P m)] {Q : N → Type x} [∀ n, LinearOrder (Q n)]

/-- **Key step of the incomparability of `D^+_α` and `D^-_α`.** Let `∑_{m∈M} P_m ↪o ∑_{n∈N} Q_n`
with all `P_m` nonempty, `M` uncountable, and suppose no uncountable suborder of `N` embeds into
`M`. Then there are an uncountable convex `F ⊆ M` and a single `n` with
`∑_{m∈F} P_m ⪯ Q_n`. -/
theorem exists_fiber_of_emb [hP : ∀ m, Nonempty (P m)] (hM : ¬ Countable M)
    (hMN : ∀ S : Set N, ¬ S.Countable → Emb S M → False)
    (f : (Σₗ m, P m) ↪o Σₗ n, Q n) :
    ∃ F : Set M, ¬ F.Countable ∧ F.OrdConnected ∧ ∃ n, Emb (Σₗ m : F, P m.1) (Q n) := by
  let pt : ∀ m, P m := fun m ↦ Classical.choice (hP m)
  let g : M → N := fun m ↦ (ofLex (f (toLex ⟨m, pt m⟩))).1
  have hg : Monotone g := by
    intro m m' h
    rcases h.lt_or_eq with h | rfl
    · exact sigma_fst_le_of_le (f.monotone (le_of_lt
        (sigma_lt_of_fst_lt (x := toLex ⟨m, pt m⟩) (y := toLex ⟨m', pt m'⟩) h)))
    · exact le_rfl
  have hrange : (Set.range g).Countable := by
    by_contra hc
    let σ : Set.range g → M := fun v ↦ Classical.choose v.2
    have hσ : ∀ v, g (σ v) = v := fun v ↦ Classical.choose_spec v.2
    refine hMN _ hc (Emb.ofStrictMono σ fun v v' hvv' ↦ ?_)
    by_contra hle
    have := hg (not_lt.mp hle)
    rw [hσ, hσ] at this
    exact absurd hvv' (not_lt.mpr this)
  have : Countable (Set.range g) := hrange.to_subtype
  obtain ⟨⟨v, hvr⟩, hF0⟩ := exists_not_countable_of_forall_exists_mem (ι := Set.range g) hM
    (fun v ↦ {m | g m = v.1}) (fun m ↦ ⟨⟨g m, m, rfl⟩, rfl⟩)
  let F0 : Set M := {m | g m = v}
  let F : Set M := {m | m ∈ F0 ∧ (∃ m₁ ∈ F0, m₁ < m) ∧ ∃ m₂ ∈ F0, m < m₂}
  refine ⟨F, not_countable_interior hF0, ⟨fun a ha b hb c hc ↦ ?_⟩, v, ?_⟩
  · refine ⟨le_antisymm ?_ ?_, ?_, ?_⟩
    · exact (hg hc.2).trans_eq hb.1
    · exact ha.1.symm.le.trans (hg hc.1)
    · obtain ⟨m₁, h₁, h₁'⟩ := ha.2.1
      exact ⟨m₁, h₁, lt_of_lt_of_le h₁' hc.1⟩
    · obtain ⟨m₂, h₂, h₂'⟩ := hb.2.2
      exact ⟨m₂, h₂, lt_of_le_of_lt hc.2 h₂'⟩
  · let ι : (Σₗ m : F, P m.1) → Σₗ m, P m := fun x ↦ toLex ⟨(ofLex x).1.1, (ofLex x).2⟩
    have hι : StrictMono ι := by
      rintro ⟨⟨m, hm⟩, p⟩ ⟨⟨m', hm'⟩, p'⟩ (⟨_, _, h⟩ | ⟨_, _, h⟩)
      · exact Sigma.Lex.left _ _ h
      · exact Sigma.Lex.right _ _ h
    let e : (Σₗ m : F, P m.1) → Σₗ n, Q n := fun x ↦ f (ι x)
    have hes : StrictMono e := fun x y h ↦ f.strictMono (hι h)
    have he : ∀ x, (ofLex (e x)).1 = v := by
      intro x
      obtain ⟨⟨m, hmF⟩, p⟩ := x
      obtain ⟨hm0, ⟨m₁, h₁, h₁'⟩, ⟨m₂, h₂, h₂'⟩⟩ := hmF
      have hlo : toLex (⟨m₁, pt m₁⟩ : Σ m, P m) < toLex ⟨m, p⟩ := sigma_lt_of_fst_lt h₁'
      have hhi : toLex (⟨m, p⟩ : Σ m, P m) < toLex ⟨m₂, pt m₂⟩ := sigma_lt_of_fst_lt h₂'
      refine le_antisymm ?_ ?_
      · have := sigma_fst_le_of_lt (f.strictMono hhi)
        exact this.trans_eq h₂
      · have := sigma_fst_le_of_lt (f.strictMono hlo)
        exact h₁.symm.le.trans this
    exact Emb.ofStrictMono (fun x ↦ sget v (e x) (he x)) fun x x' hxx' ↦
      sget_lt _ _ (hes hxx')

end Fiber

/-! ### Labellings of `B × (B × ℕ)` -/

section Labels

variable {B : Type u} [LinearOrder B] {Λ : Type v}

/-- The label of an index `m = (b, (b', n)) ∈ B × (B × ℕ)`: it depends only on `(b', n)`, via an
injection `s : B → ω₁` and a labelling `g : ω₁ × ℕ → Λ`. -/
@[expose] def lab (s : B → Omega1.{u}) (g : Omega1.{u} × ℕ → Λ) (m : B ×ₗ (B ×ₗ ℕ)) : Λ :=
  g (s (ofLex (ofLex m).2).1, (ofLex (ofLex m).2).2)

/-- A labelling `g : ω₁ × ℕ → Λ` in which every label occurs in all late enough columns. -/
@[expose] def EventuallySurj (g : Omega1.{u} × ℕ → Λ) : Prop :=
  ∀ k, ∃ ν₀, ∀ ν, ν₀ ≤ ν → ∃ n, g (ν, n) = k

variable {s : B → Omega1.{u}} {g : Omega1.{u} × ℕ → Λ}

omit [LinearOrder B] in
/-- Every uncountable `W ⊆ B` meets every label. -/
private theorem exists_hit (hs : Function.Injective s) (hg : EventuallySurj g) (W : Set B)
    (hW : ¬ W.Countable) (k : Λ) : ∃ b ∈ W, ∃ n, g (s b, n) = k := by
  obtain ⟨ν₀, hν₀⟩ := hg k
  have hW' : ¬ (s '' W).Countable := fun h ↦
    hW ((h.preimage hs).mono (Set.subset_preimage_image s W))
  obtain ⟨_, ⟨b, hb, rfl⟩, hlt⟩ := exists_gt_of_not_countable_omega1 _ hW' ν₀
  obtain ⟨n, hn⟩ := hν₀ (s b) hlt.le
  exact ⟨b, hb, n, hn⟩

omit [LinearOrder B] in
/-- Every block `{b} × (B × ℕ)` carries every label. -/
theorem block_hit (hB : ¬ Countable B) (hs : Function.Injective s) (hg : EventuallySurj g)
    (b : B) (k : Λ) : ∃ x : B ×ₗ ℕ, lab s g (toLex (b, x)) = k := by
  obtain ⟨b', -, n, hn⟩ :=
    exists_hit hs hg Set.univ (fun h ↦ hB (Set.countable_univ_iff.mp h)) k
  exact ⟨toLex (b', n), hn⟩

/-- An uncountable convex subset of `B × X` (with `B` dense, `X` uncountable) has an
uncountable fibre. -/
private theorem exists_fiber_not_countable [DenselyOrdered B] {X : Type w} [LinearOrder X]
    (hX : ¬ Countable X) (F : Set (B ×ₗ X)) (hF : F.OrdConnected) (hFc : ¬ F.Countable) :
    ∃ b₀, ¬ {x | toLex (b₀, x) ∈ F}.Countable := by
  by_cases h : ∃ p ∈ F, ∃ q ∈ F, (ofLex p).1 < (ofLex q).1
  · obtain ⟨p, hp, q, hq, hpq⟩ := h
    obtain ⟨b₀, h1, h2⟩ := exists_between hpq
    refine ⟨b₀, fun hc ↦ hX ?_⟩
    have : {x | toLex (b₀, x) ∈ F} = Set.univ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      refine hF.out hp hq ⟨le_of_lt ?_, le_of_lt ?_⟩
      · obtain ⟨p1, p2⟩ := p
        exact lex_lt_iff.mpr (Or.inl h1)
      · obtain ⟨q1, q2⟩ := q
        exact lex_lt_iff.mpr (Or.inl h2)
    rw [this] at hc
    exact Set.countable_univ_iff.mp hc
  · push Not at h
    obtain ⟨p₀, hp₀⟩ : F.Nonempty :=
      Set.nonempty_iff_ne_empty.mpr fun he ↦ hFc (he ▸ Set.countable_empty)
    refine ⟨(ofLex p₀).1, fun hc ↦ hFc ((hc.image fun x ↦ toLex ((ofLex p₀).1, x)).mono ?_)⟩
    intro p hp
    have : (ofLex p).1 = (ofLex p₀).1 := le_antisymm (h p₀ hp₀ p hp) (h p hp p₀ hp₀)
    refine ⟨(ofLex p).2, ?_, ?_⟩
    · change toLex ((ofLex p₀).1, (ofLex p).2) ∈ F
      rw [← this]
      exact hp
    · change toLex ((ofLex p₀).1, (ofLex p).2) = p
      rw [← this]
      rfl

/-- An uncountable convex `V ⊆ B × ℕ` contains uncountably many full columns `{b} × ℕ`. -/
private theorem not_countable_full_columns (V : Set (B ×ₗ ℕ)) (hV : V.OrdConnected)
    (hVc : ¬ V.Countable) : ¬ {b | ∀ n, toLex (b, n) ∈ V}.Countable := by
  let P : Set B := (fun p ↦ (ofLex p).1) '' V
  have hP : ¬ P.Countable := by
    intro hc
    refine hVc (((hc.prod (Set.countable_univ (α := ℕ))).image
      fun q ↦ toLex q).mono fun p hp ↦ ?_)
    exact ⟨ofLex p, ⟨⟨p, hp, rfl⟩, Set.mem_univ _⟩, rfl⟩
  refine fun hc ↦ not_countable_interior hP (hc.mono ?_)
  rintro b ⟨-, ⟨_, ⟨p₁, hp₁, rfl⟩, h₁⟩, ⟨_, ⟨p₂, hp₂, rfl⟩, h₂⟩⟩ n
  refine hV.out hp₁ hp₂ ⟨le_of_lt ?_, le_of_lt ?_⟩
  · obtain ⟨a, k⟩ := p₁
    exact lex_lt_iff.mpr (Or.inl h₁)
  · obtain ⟨a, k⟩ := p₂
    exact lex_lt_iff.mpr (Or.inl h₂)

/-- **Every uncountable convex subset of `B × (B × ℕ)` carries every label.** -/
theorem convex_hit [DenselyOrdered B] (hB : ¬ Countable B) (hs : Function.Injective s)
    (hg : EventuallySurj g) (F : Set (B ×ₗ (B ×ₗ ℕ))) (hF : F.OrdConnected)
    (hFc : ¬ F.Countable) (k : Λ) : ∃ m ∈ F, lab s g m = k := by
  have hX : ¬ Countable (B ×ₗ ℕ) := fun h ↦ hB (by
    obtain ⟨f, hf⟩ := h.exists_injective_nat
    exact ⟨fun b ↦ f (toLex (b, 0)), fun a b hab ↦ by
      have := hf hab
      exact congrArg (fun p ↦ (ofLex p).1) this⟩)
  obtain ⟨b₀, hb₀⟩ := exists_fiber_not_countable hX F hF hFc
  have hV : ({x | toLex (b₀, x) ∈ F} : Set (B ×ₗ ℕ)).OrdConnected := by
    refine ⟨fun x hx y hy z hz ↦ hF.out hx hy ⟨?_, ?_⟩⟩
    · obtain ⟨x1, x2⟩ := x; obtain ⟨z1, z2⟩ := z
      rcases hz.1.lt_or_eq with h | h
      · exact le_of_lt (lex_lt_iff.mpr (Or.inr ⟨rfl, h⟩))
      · rw [h]
    · obtain ⟨y1, y2⟩ := y; obtain ⟨z1, z2⟩ := z
      rcases hz.2.lt_or_eq with h | h
      · exact le_of_lt (lex_lt_iff.mpr (Or.inr ⟨rfl, h⟩))
      · rw [h]
  obtain ⟨b', hb', n, hn⟩ := exists_hit hs hg _ (not_countable_full_columns _ hV hb₀) k
  exact ⟨toLex (b₀, toLex (b', n)), hb' n, hn⟩

end Labels

end Papers.martinez_ranero_wqo_aronszajn_lines_2011
