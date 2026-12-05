module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianqin Zhou, Jun Liu, Wanquan Liu,
   "Characterization of $2^n$-periodic binary sequences with fixed 3-error or 4-error linear
   complexity", arXiv:1112.6047, https://arxiv.org/abs/1112.6047. Original paper copyright (c)
   2011 the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1112_6047.Preliminaries

import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quotient Coset Framework for $k$-Error Linear Complexity Counting

This module establishes the coset-counting framework for $k$-error linear complexity distributions
of $2^n$-periodic binary sequences (`arXiv:1112.6047`):

1. **Hamming balls, weight shells, and complexity subspaces**: `ballEven`, `ballOdd`,
   `weightShell` (`card_weightShell`), and `subspaceLe` ($V_c = \{s : L(s) \le c\}$, cardinality
   $2^c$ via `card_subspaceLe`).
2. **Polynomial quotient `polyMod` and `goodCosetCard`**: `goodCosetCard B f g` counts the
   `f`-classes in `B.image f` on which `g` is constant. Includes kernel invariance
   (`goodCosetCard_congr`), surjection pushforward (`goodCosetCard_image_factor`), fiber
   decomposition (`goodCosetCard_pair`), translation invariance (`goodCosetCard_translate`),
   and exact evaluation on finite $\mathbb{F}_2$-subgroups (`goodCosetCard_subgroup`).
3. **Master counting identities**: `countKErrorLinearComplexityLt_zero`,
   `countKErrorLinearComplexityEq_zero`, `countKErrorLinearComplexityLt_eq_goodCosetCard`, and
   `countKErrorLinearComplexityEq_eq_goodCosetCard`.
-/

public section

open Finset Polynomial

namespace Papers.arxiv_1112_6047

/-! ### 1. Hamming Balls, Weight Shells, and Subspaces $V_c$ -/

/-- Even-weight vectors in the closed Hamming ball of radius `k` in $\mathbb{F}_2^{2^n}$. -/
def ballEven (n k : ℕ) : Finset (Fin (2 ^ n) → ZMod 2) :=
  (hammingBall n k).filter fun e ↦ Even (hammingNorm e)

/-- Odd-weight vectors in the closed Hamming ball of radius `k` in $\mathbb{F}_2^{2^n}$. -/
def ballOdd (n k : ℕ) : Finset (Fin (2 ^ n) → ZMod 2) :=
  (hammingBall n k).filter fun e ↦ Odd (hammingNorm e)

/-- Weight shell of vectors in $\mathbb{F}_2^{2^n}$ with exact Hamming weight `w`. -/
def weightShell (n w : ℕ) : Finset (Fin (2 ^ n) → ZMod 2) :=
  Finset.univ.filter fun e ↦ hammingNorm e = w

/-- Linear subspace $V_c = \{s \in \mathbb{F}_2^{2^n} : L(s) \le c\}$. -/
noncomputable def subspaceLe (n c : ℕ) : Finset (Fin (2 ^ n) → ZMod 2) :=
  Finset.univ.filter fun s ↦ linearComplexity s ≤ c

@[simp]
theorem mem_ballEven {n k : ℕ} {e : Fin (2 ^ n) → ZMod 2} :
    e ∈ ballEven n k ↔ hammingNorm e ≤ k ∧ Even (hammingNorm e) := by
  simp [ballEven]

@[simp]
theorem mem_ballOdd {n k : ℕ} {e : Fin (2 ^ n) → ZMod 2} :
    e ∈ ballOdd n k ↔ hammingNorm e ≤ k ∧ Odd (hammingNorm e) := by
  simp [ballOdd]

@[simp]
theorem mem_weightShell {n w : ℕ} {e : Fin (2 ^ n) → ZMod 2} :
    e ∈ weightShell n w ↔ hammingNorm e = w := by
  simp [weightShell]

@[simp]
theorem mem_subspaceLe {n c : ℕ} {s : Fin (2 ^ n) → ZMod 2} :
    s ∈ subspaceLe n c ↔ linearComplexity s ≤ c := by
  simp [subspaceLe]

/-- The number of vectors in $\mathbb{F}_2^{2^n}$ of Hamming weight `w` is $\binom{2^n}{w}$. -/
theorem card_weightShell (n w : ℕ) : (weightShell n w).card = (2 ^ n).choose w := by
  have hbij :
      (weightShell n w).card =
        ((Finset.univ : Finset (Fin (2 ^ n))).powersetCard w).card := by
    refine Finset.card_bij (fun e _ ↦ seqSupport e) ?_ ?_ ?_
    · intro e he
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.subset_univ _, ?_⟩
      rw [card_seqSupport_eq_hammingNorm]
      exact mem_weightShell.mp he
    · intro e₁ _ e₂ _ heq
      rw [← indicatorSeq_seqSupport e₁, ← indicatorSeq_seqSupport e₂, heq]
    · intro A hA
      rw [Finset.mem_powersetCard] at hA
      exact ⟨indicatorSeq A, mem_weightShell.mpr (by rw [hammingNorm_indicatorSeq, hA.2]),
        seqSupport_indicatorSeq A⟩
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Cardinality of `ballEven n 2` is $1 + \binom{2^n}{2}$. -/
theorem card_ballEven_two (n : ℕ) : (ballEven n 2).card = 1 + (2 ^ n).choose 2 := by
  have hsplit : ballEven n 2 = weightShell n 0 ∪ weightShell n 2 := by
    ext e
    simp only [mem_ballEven, Finset.mem_union, mem_weightShell]
    constructor
    · rintro ⟨hle, hev⟩
      rcases hev with ⟨m, hm⟩
      omega
    · rintro (h0 | h2)
      · exact ⟨by omega, by rw [h0]; exact ⟨0, rfl⟩⟩
      · exact ⟨by omega, by rw [h2]; exact ⟨1, rfl⟩⟩
  have hdisj : Disjoint (weightShell n 0) (weightShell n 2) := by
    rw [Finset.disjoint_left]
    intro e h0 h2
    rw [mem_weightShell] at h0 h2
    omega
  rw [hsplit, Finset.card_union_of_disjoint hdisj, card_weightShell, card_weightShell,
    Nat.choose_zero_right]

/-- Cardinality of `ballOdd n 3` is $2^n + \binom{2^n}{3}$. -/
theorem card_ballOdd_three (n : ℕ) : (ballOdd n 3).card = 2 ^ n + (2 ^ n).choose 3 := by
  have hsplit : ballOdd n 3 = weightShell n 1 ∪ weightShell n 3 := by
    ext e
    simp only [mem_ballOdd, Finset.mem_union, mem_weightShell]
    constructor
    · rintro ⟨hle, hodd⟩
      rcases hodd with ⟨m, hm⟩
      omega
    · rintro (h1 | h3)
      · exact ⟨by omega, by rw [h1]; exact ⟨0, rfl⟩⟩
      · exact ⟨by omega, by rw [h3]; exact ⟨1, rfl⟩⟩
  have hdisj : Disjoint (weightShell n 1) (weightShell n 3) := by
    rw [Finset.disjoint_left]
    intro e h1 h3
    rw [mem_weightShell] at h1 h3
    omega
  rw [hsplit, Finset.card_union_of_disjoint hdisj, card_weightShell, card_weightShell,
    Nat.choose_one_right]

/-- Cardinality of `ballEven n 4` is $1 + \binom{2^n}{2} + \binom{2^n}{4}$. -/
theorem card_ballEven_four (n : ℕ) :
    (ballEven n 4).card = 1 + (2 ^ n).choose 2 + (2 ^ n).choose 4 := by
  have hsplit : ballEven n 4 = (weightShell n 0 ∪ weightShell n 2) ∪ weightShell n 4 := by
    ext e
    simp only [mem_ballEven, Finset.mem_union, mem_weightShell]
    constructor
    · rintro ⟨hle, hev⟩
      rcases hev with ⟨m, hm⟩
      omega
    · rintro ((h0 | h2) | h4)
      · exact ⟨by omega, by rw [h0]; exact ⟨0, rfl⟩⟩
      · exact ⟨by omega, by rw [h2]; exact ⟨1, rfl⟩⟩
      · exact ⟨by omega, by rw [h4]; exact ⟨2, rfl⟩⟩
  have hdisj1 : Disjoint (weightShell n 0) (weightShell n 2) := by
    rw [Finset.disjoint_left]
    intro e h0 h2
    rw [mem_weightShell] at h0 h2
    omega
  have hdisj2 : Disjoint (weightShell n 0 ∪ weightShell n 2) (weightShell n 4) := by
    rw [Finset.disjoint_left]
    intro e h02 h4
    simp only [Finset.mem_union, mem_weightShell] at h02 h4
    omega
  rw [hsplit, Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
    card_weightShell, card_weightShell, card_weightShell, Nat.choose_zero_right]

/-- The subspace $V_c = \{s \in \mathbb{F}_2^{2^n} : L(s) \le c\}$ has cardinality $2^c$ for
all $c \le 2^n$. -/
theorem card_subspaceLe {n c : ℕ} (hc : c ≤ 2 ^ n) : (subspaceLe n c).card = 2 ^ c := by
  induction c with
  | zero =>
    have heq : subspaceLe n 0 = Finset.univ.filter (fun s : Fin (2 ^ n) → ZMod 2 ↦
        linearComplexity s = 0) := by
      ext s; simp
    rw [heq, ← countLinearComplexity_eq, lemma_3_2 n 0 hc]
    simp
  | succ c ih =>
    have hle : c ≤ 2 ^ n := Nat.le_of_succ_le hc
    have hsplit : subspaceLe n (c + 1) =
        subspaceLe n c ∪ Finset.univ.filter (fun s : Fin (2 ^ n) → ZMod 2 ↦
          linearComplexity s = c + 1) := by
      ext s
      simp only [mem_subspaceLe, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    have hdisj : Disjoint (subspaceLe n c)
        (Finset.univ.filter fun s : Fin (2 ^ n) → ZMod 2 ↦ linearComplexity s = c + 1) := by
      rw [Finset.disjoint_left]
      intro s h1 h2
      rw [mem_subspaceLe] at h1
      have h2' := (Finset.mem_filter.mp h2).2
      omega
    rw [hsplit, Finset.card_union_of_disjoint hdisj, ih hle, ← countLinearComplexity_eq,
      lemma_3_2 n (c + 1) hc]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel]
    rw [pow_succ']
    omega

/-! ### 2. Polynomial Quotient Map `polyMod` and `goodCosetCard` -/

/-- Remainder of `seqPoly s` modulo $(1 + X)^d$ in `(ZMod 2)[X]`. -/
noncomputable def polyMod {n : ℕ} (d : ℕ) (s : Fin (2 ^ n) → ZMod 2) : Polynomial (ZMod 2) :=
  seqPoly s %ₘ ((1 + Polynomial.X) ^ d)

theorem polyMod_add {n : ℕ} (d : ℕ) (s t : Fin (2 ^ n) → ZMod 2) :
    polyMod d (s + t) = polyMod d s + polyMod d t := by
  simp [polyMod, seqPoly_add, Polynomial.add_modByMonic]

theorem polyMod_eq_of_dvd_sub {n m d : ℕ} {s : Fin (2 ^ n) → ZMod 2} {t : Fin (2 ^ m) → ZMod 2}
    (hdiv : (1 + Polynomial.X) ^ d ∣ seqPoly s - seqPoly t) :
    polyMod d s = polyMod d t :=
  Polynomial.modByMonic_eq_of_dvd_sub (monic_one_add_X.pow d) hdiv

theorem polyMod_eq_iff_dvd {n : ℕ} (d : ℕ) (s t : Fin (2 ^ n) → ZMod 2) :
    polyMod d s = polyMod d t ↔ (1 + Polynomial.X) ^ d ∣ seqPoly (s + t) := by
  have hmon : ((1 + Polynomial.X : Polynomial (ZMod 2)) ^ d).Monic := monic_one_add_X.pow d
  have hsub : seqPoly s - seqPoly t = seqPoly (s + t) := by
    rw [seqPoly_add]
    exact CharTwo.sub_eq_add (seqPoly s) (seqPoly t)
  constructor
  · intro heq
    rw [← hsub, ← Polynomial.modByMonic_eq_zero_iff_dvd hmon, Polynomial.sub_modByMonic]
    change polyMod d s - polyMod d t = 0
    rw [heq, sub_self]
  · intro hdvd
    rw [← hsub] at hdvd
    exact Polynomial.modByMonic_eq_of_dvd_sub hmon hdvd

theorem polyMod_eq_iff_linearComplexity_le {n c : ℕ} (hc : c ≤ 2 ^ n)
    (s t : Fin (2 ^ n) → ZMod 2) :
    polyMod (2 ^ n - c) s = polyMod (2 ^ n - c) t ↔ linearComplexity (s + t) ≤ c := by
  rw [polyMod_eq_iff_dvd, linearComplexity_le_iff_dvd hc]

/-- Given a finite set `B` and maps `f : α → β`, `g : α → γ`, `goodCosetCard B f g` is the
number of `f`-classes `y ∈ B.image f` on which `g` is constant (takes exactly 1 value). -/
def goodCosetCard {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (B : Finset α) (f : α → β) (g : α → γ) : ℕ :=
  ((B.image f).filter fun y ↦ ((B.filter fun e ↦ f e = y).image g).card = 1).card

/-- Alternative characterization: a class `y ∈ B.image f` is good iff all `a, b ∈ B` in class
`y` have the same `g`-value. -/
theorem card_image_eq_one_iff {α γ : Type*} [DecidableEq γ] {S : Finset α}
    (hS : S.Nonempty) (g : α → γ) :
    (S.image g).card = 1 ↔ ∀ a ∈ S, ∀ b ∈ S, g a = g b := by
  rw [Finset.card_eq_one]
  constructor
  · rintro ⟨z, hz⟩ a ha b hb
    have h1 : g a ∈ ({z} : Finset γ) := hz ▸ Finset.mem_image_of_mem g ha
    have h2 : g b ∈ ({z} : Finset γ) := hz ▸ Finset.mem_image_of_mem g hb
    simp only [Finset.mem_singleton] at h1 h2
    exact h1.trans h2.symm
  · intro hall
    rcases hS with ⟨a₀, ha₀⟩
    refine ⟨g a₀, ?_⟩
    ext z
    simp only [Finset.mem_image, Finset.mem_singleton]
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact hall b hb a₀ ha₀
    · rintro rfl
      exact ⟨a₀, ha₀, rfl⟩

/-- `goodCosetCard B f g` depends only on the equivalence relations `f a = f b` and
`(f a = f b ∧ g a = g b)` on `B`. -/
theorem goodCosetCard_congr {α β γ β' γ' : Type*}
    [DecidableEq β] [DecidableEq γ] [DecidableEq β'] [DecidableEq γ']
    (B : Finset α) (f : α → β) (g : α → γ) (f' : α → β') (g' : α → γ')
    (hf : ∀ a ∈ B, ∀ b ∈ B, f a = f b ↔ f' a = f' b)
    (hfg : ∀ a ∈ B, ∀ b ∈ B, f a = f b → (g a = g b ↔ g' a = g' b)) :
    goodCosetCard B f g = goodCosetCard B f' g' := by
  classical
  unfold goodCosetCard
  have hrep : ∀ y ∈ B.image f, ∃ a ∈ B, f a = y := fun y hy ↦ Finset.mem_image.mp hy
  refine Finset.card_bij
    (fun y hy ↦ f' (hrep y (Finset.mem_filter.mp hy).1).choose) ?_ ?_ ?_
  · intro y hy
    rcases Finset.mem_filter.mp hy with ⟨hy_im, hy_card⟩
    have ha_mem : (hrep y hy_im).choose ∈ B := (hrep y hy_im).choose_spec.1
    have ha_eq : f (hrep y hy_im).choose = y := (hrep y hy_im).choose_spec.2
    refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem f' ha_mem, ?_⟩
    have hne : (B.filter fun e ↦ f e = y).Nonempty :=
      ⟨_, Finset.mem_filter.mpr ⟨ha_mem, ha_eq⟩⟩
    have hne' : (B.filter fun e ↦ f' e = f' (hrep y hy_im).choose).Nonempty :=
      ⟨_, Finset.mem_filter.mpr ⟨ha_mem, rfl⟩⟩
    rw [card_image_eq_one_iff hne']
    have hall := (card_image_eq_one_iff hne g).mp hy_card
    intro a ha b hb
    rcases Finset.mem_filter.mp ha with ⟨haB, haf'⟩
    rcases Finset.mem_filter.mp hb with ⟨hbB, hbf'⟩
    have haf : f a = y := ha_eq ▸ (hf a haB _ ha_mem).mpr haf'
    have hbf : f b = y := ha_eq ▸ (hf b hbB _ ha_mem).mpr hbf'
    exact (hfg a haB b hbB (haf.trans hbf.symm)).mp
      (hall a (Finset.mem_filter.mpr ⟨haB, haf⟩) b (Finset.mem_filter.mpr ⟨hbB, hbf⟩))
  · intro y₁ hy₁ y₂ hy₂ heq
    have h1 := (hrep y₁ (Finset.mem_filter.mp hy₁).1).choose_spec
    have h2 := (hrep y₂ (Finset.mem_filter.mp hy₂).1).choose_spec
    rw [← h1.2, ← h2.2]
    exact (hf _ h1.1 _ h2.1).mpr heq
  · intro y' hy'
    rcases Finset.mem_filter.mp hy' with ⟨hy'_im, hy'_card⟩
    rcases Finset.mem_image.mp hy'_im with ⟨a, haB, rfl⟩
    have hfa_im : f a ∈ B.image f := Finset.mem_image_of_mem f haB
    have hne : (B.filter fun e ↦ f e = f a).Nonempty :=
      ⟨a, Finset.mem_filter.mpr ⟨haB, rfl⟩⟩
    have hne' : (B.filter fun e ↦ f' e = f' a).Nonempty :=
      ⟨a, Finset.mem_filter.mpr ⟨haB, rfl⟩⟩
    have hgood : ((B.filter fun e ↦ f e = f a).image g).card = 1 := by
      rw [card_image_eq_one_iff hne]
      have hall' := (card_image_eq_one_iff hne' g').mp hy'_card
      intro u hu v hv
      rcases Finset.mem_filter.mp hu with ⟨huB, huf⟩
      rcases Finset.mem_filter.mp hv with ⟨hvB, hvf⟩
      have huf' : f' u = f' a := (hf u huB a haB).mp huf
      have hvf' : f' v = f' a := (hf v hvB a haB).mp hvf
      exact (hfg u huB v hvB (huf.trans hvf.symm)).mpr
        (hall' u (Finset.mem_filter.mpr ⟨huB, huf'⟩) v (Finset.mem_filter.mpr ⟨hvB, hvf'⟩))
    refine ⟨f a, Finset.mem_filter.mpr ⟨hfa_im, hgood⟩, ?_⟩
    have hc := (hrep (f a) hfa_im).choose_spec
    exact (hf _ hc.1 a haB).mp hc.2

/-- `goodCosetCard` pushes forward along any surjection `π : B → B'` that factors `f` and `g`. -/
theorem goodCosetCard_image_factor {α α' β γ : Type*}
    [DecidableEq α'] [DecidableEq β] [DecidableEq γ]
    (B : Finset α) (π : α → α') (f : α' → β) (g : α' → γ) :
    goodCosetCard B (fun e ↦ f (π e)) (fun e ↦ g (π e)) = goodCosetCard (B.image π) f g := by
  unfold goodCosetCard
  have him : B.image (fun e ↦ f (π e)) = (B.image π).image f := by
    rw [Finset.image_image]; rfl
  rw [him]
  congr 1
  ext y
  simp only [Finset.mem_filter]
  refine and_congr_right fun _ ↦ ?_
  have hset :
      (B.filter fun e ↦ f (π e) = y).image (fun e ↦ g (π e)) =
        ((B.image π).filter fun e ↦ f e = y).image g := by
    ext z
    simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨e, ⟨heB, hfe⟩, rfl⟩
      exact ⟨π e, ⟨⟨e, heB, rfl⟩, hfe⟩, rfl⟩
    · rintro ⟨x, ⟨⟨e, heB, rfl⟩, hfe⟩, rfl⟩
      exact ⟨e, ⟨heB, hfe⟩, rfl⟩
  rw [hset]

/-- When every `f`-fiber has at most 2 distinct `g`-values,
`2 * (B.image f).card = (B.image (fun e ↦ (f e, g e))).card + goodCosetCard B f g`. -/
theorem two_mul_card_image_eq_add_goodCosetCard {α β γ : Type*}
    [DecidableEq β] [DecidableEq γ]
    (B : Finset α) (f : α → β) (g : α → γ)
    (hle2 : ∀ y ∈ B.image f, ((B.filter fun e ↦ f e = y).image g).card ≤ 2) :
    2 * (B.image f).card =
      (B.image fun e ↦ (f e, g e)).card + goodCosetCard B f g := by
  have hpair_card :
      (B.image fun e ↦ (f e, g e)).card =
        ∑ y ∈ B.image f, ((B.filter fun e ↦ f e = y).image g).card := by
    have hbiUnion :
        (B.image fun e ↦ (f e, g e)) =
          (B.image f).biUnion fun y ↦
            ((B.filter fun e ↦ f e = y).image g).image (fun z ↦ (y, z)) := by
      ext ⟨y, z⟩
      simp only [Finset.mem_image, Finset.mem_biUnion, Finset.mem_filter, Prod.mk.injEq]
      constructor
      · rintro ⟨e, heB, rfl, rfl⟩
        exact ⟨f e, ⟨e, heB, rfl⟩, g e, ⟨e, ⟨heB, rfl⟩, rfl⟩, rfl, rfl⟩
      · rintro ⟨y', _, z', ⟨e, ⟨heB, hfe⟩, rfl⟩, rfl, rfl⟩
        exact ⟨e, heB, hfe, rfl⟩
    rw [hbiUnion, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun y _ ↦ ?_
      exact Finset.card_image_of_injective _ fun z₁ z₂ h ↦ (Prod.mk.inj h).2
    · intro y₁ _ y₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hp2 with ⟨_, _, h⟩
      exact hne (Prod.mk.inj h).1.symm
  rw [hpair_card, goodCosetCard]
  have hsum :
      ∑ y ∈ B.image f,
          (((B.filter fun e ↦ f e = y).image g).card +
            if ((B.filter fun e ↦ f e = y).image g).card = 1 then 1 else 0) =
        ∑ _y ∈ B.image f, 2 := by
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    have h1 : 1 ≤ ((B.filter fun e ↦ f e = y).image g).card := by
      rcases Finset.mem_image.mp hy with ⟨e, heB, rfl⟩
      exact Finset.card_pos.mpr
        ⟨g e, Finset.mem_image_of_mem g (Finset.mem_filter.mpr ⟨heB, rfl⟩)⟩
    have h2 := hle2 y hy
    split_ifs with heq <;> omega
  rw [Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id] at hsum
  simp only [Finset.sum_const, smul_eq_mul, mul_comm _ 2] at hsum
  omega

/-- Fiber decomposition of `goodCosetCard` when the coarse projection has the form
`e ↦ (w e, f₂ e)`. -/
theorem goodCosetCard_pair {α ω β γ : Type*}
    [DecidableEq ω] [DecidableEq β] [DecidableEq γ]
    (B : Finset α) (w : α → ω) (f₂ : α → β) (g : α → γ) :
    goodCosetCard B (fun e ↦ (w e, f₂ e)) g =
      ∑ x ∈ B.image w, goodCosetCard (B.filter fun e ↦ w e = x) f₂ g := by
  unfold goodCosetCard
  have hbiUnion :
      ((B.image fun e ↦ (w e, f₂ e)).filter fun p ↦
          ((B.filter fun e ↦ (w e, f₂ e) = p).image g).card = 1) =
        (B.image w).biUnion fun x ↦
          (((B.filter fun e ↦ w e = x).image f₂).filter fun y ↦
            (((B.filter fun e ↦ w e = x).filter fun e ↦ f₂ e = y).image g).card = 1).image
              (fun y ↦ (x, y)) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_biUnion, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨e, heB, rfl, rfl⟩, hcard⟩
      refine ⟨w e, ⟨e, heB, rfl⟩, f₂ e, ⟨⟨e, ⟨heB, rfl⟩, rfl⟩, ?_⟩, rfl, rfl⟩
      convert hcard using 3
      ext a
      simp [and_assoc]
    · rintro ⟨x', _, y', ⟨⟨e, ⟨heB, hwe⟩, hf2e⟩, hcard⟩, rfl, rfl⟩
      refine ⟨⟨e, heB, hwe, hf2e⟩, ?_⟩
      convert hcard using 3
      ext a
      simp [and_assoc]
  rw [hbiUnion, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    exact Finset.card_image_of_injective _ fun y₁ y₂ h ↦ (Prod.mk.inj h).2
  · intro x₁ _ x₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hp2 with ⟨_, _, h⟩
    exact hne (Prod.mk.inj h).1.symm

/-- Translating a finite set inside an additive group preserves `goodCosetCard` for additive
maps. -/
theorem goodCosetCard_translate {V β γ : Type*}
    [AddCommGroup V] [DecidableEq V] [AddCommGroup β] [DecidableEq β]
    [AddCommGroup γ] [DecidableEq γ]
    (B : Finset V) (t : V) (f : V →+ β) (g : V →+ γ) :
    goodCosetCard (B.image (t + ·)) f g = goodCosetCard B f g := by
  rw [← goodCosetCard_image_factor B (t + ·) f g]
  refine goodCosetCard_congr B (fun e ↦ f (t + e)) (fun e ↦ g (t + e)) f g ?_ ?_
  · intro a _ b _
    simp [map_add]
  · intro a _ b _ _
    simp [map_add]

/-- When `g = f`, every `f`-coset has a singleton `f`-image, so `goodCosetCard B f f` equals
`(B.image f).card`. -/
theorem goodCosetCard_self {α β : Type*} [DecidableEq β] (B : Finset α) (f : α → β) :
    goodCosetCard B f f = (B.image f).card := by
  unfold goodCosetCard
  rw [Finset.filter_true_of_mem]
  intro y hy
  rcases Finset.mem_image.mp hy with ⟨a₀, ha₀, rfl⟩
  have hne : (B.filter fun e ↦ f e = f a₀).Nonempty := ⟨a₀, Finset.mem_filter.mpr ⟨ha₀, rfl⟩⟩
  exact (card_image_eq_one_iff hne f).mpr
    fun a ha b hb ↦ (Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm

/-- On a singleton `{a}`, `goodCosetCard {a} f g = 1`. -/
theorem goodCosetCard_singleton {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (a : α) (f : α → β) (g : α → γ) :
    goodCosetCard {a} f g = 1 := by
  unfold goodCosetCard
  rw [Finset.image_singleton]
  have h1 : (({a} : Finset α).filter (fun e ↦ f e = f a)).image g = {g a} := by
    rw [Finset.filter_singleton, ite_eq_left rfl, Finset.image_singleton]
  rw [Finset.filter_singleton, ite_eq_left (by rw [h1, Finset.card_singleton]),
    Finset.card_singleton]

/-- If every `a ∈ B` has a twin `b ∈ B` in the same `f`-fiber with `g b ≠ g a`, then
`goodCosetCard B f g = 0`. -/
theorem goodCosetCard_eq_zero_of_forall_twin {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (B : Finset α) (f : α → β) (g : α → γ)
    (htwin : ∀ a ∈ B, ∃ b ∈ B, f b = f a ∧ g b ≠ g a) :
    goodCosetCard B f g = 0 := by
  unfold goodCosetCard
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro y hy hcard1
  rcases Finset.mem_image.mp hy with ⟨a, haB, rfl⟩
  obtain ⟨b, hbB, hfb, hgb⟩ := htwin a haB
  have hne : (B.filter fun e ↦ f e = f a).Nonempty := ⟨a, Finset.mem_filter.mpr ⟨haB, rfl⟩⟩
  have hall := (card_image_eq_one_iff hne g).mp hcard1
  exact hgb (hall b (Finset.mem_filter.mpr ⟨hbB, hfb⟩) a (Finset.mem_filter.mpr ⟨haB, rfl⟩))

/-- When `A` and `B` have disjoint `f`-images, `goodCosetCard` is additive on `A ∪ B`. -/
theorem goodCosetCard_union_of_disjoint_image {α β γ : Type*}
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (A B : Finset α) (f : α → β) (g : α → γ)
    (hdisj : Disjoint (A.image f) (B.image f)) :
    goodCosetCard (A ∪ B) f g = goodCosetCard A f g + goodCosetCard B f g := by
  unfold goodCosetCard
  rw [Finset.image_union, Finset.filter_union, Finset.card_union_of_disjoint
    (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  congr 1
  · refine congr_arg Finset.card (Finset.filter_congr fun y hy ↦ ?_)
    have hfilt : (A ∪ B).filter (fun e ↦ f e = y) = A.filter (fun e ↦ f e = y) := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨heA | heB, hfe⟩
        · exact ⟨heA, hfe⟩
        · exact absurd (hfe ▸ Finset.mem_image_of_mem f heB) (Finset.disjoint_left.mp hdisj hy)
      · rintro ⟨heA, hfe⟩; exact ⟨Or.inl heA, hfe⟩
    rw [hfilt]
  · refine congr_arg Finset.card (Finset.filter_congr fun y hy ↦ ?_)
    have hfilt : (A ∪ B).filter (fun e ↦ f e = y) = B.filter (fun e ↦ f e = y) := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨heA | heB, hfe⟩
        · exact absurd (hfe ▸ Finset.mem_image_of_mem f heA) (Finset.disjoint_right.mp hdisj hy)
        · exact ⟨heB, hfe⟩
      · rintro ⟨heB, hfe⟩; exact ⟨Or.inr heB, hfe⟩
    rw [hfilt]

/-- Triangle inequality for Hamming weight on binary sequences. -/
theorem hammingNorm_add_le_add {ι : Type*} [Fintype ι] (s t : ι → ZMod 2) :
    hammingNorm (s + t) ≤ hammingNorm s + hammingNorm t := by
  rw [← hammingDist_eq_hammingNorm_add]
  calc
    hammingDist s t ≤ hammingDist s 0 + hammingDist 0 t := hammingDist_triangle s 0 t
    _ = hammingNorm s + hammingNorm t := by
      rw [hammingDist_zero_right, hammingDist_comm, hammingDist_zero_right]

/-- On a finite subgroup `G` of an $\mathbb{F}_2$-vector space (closed under `+`, with
`a + a = 0`) and additive maps `f : V →+ β` and `g : V →+ ZMod 2`, `goodCosetCard G f g` is `0`
if some `v ∈ G` satisfies `f v = 0 ∧ g v = 1`, and `(G.image f).card` otherwise. -/
theorem goodCosetCard_subgroup {V β : Type*}
    [AddCommGroup V] [AddCommGroup β] [DecidableEq β]
    (G : Finset V)
    (hGadd : ∀ a ∈ G, ∀ b ∈ G, a + b ∈ G)
    (hGself : ∀ a : V, a + a = 0)
    (f : V →+ β) (g : V →+ ZMod 2) :
    goodCosetCard G f g =
      if ∃ v ∈ G, f v = 0 ∧ g v = 1 then 0 else (G.image f).card := by
  classical
  unfold goodCosetCard
  split_ifs with hex
  · rcases hex with ⟨v, hvG, hfv, hgv⟩
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨a, haG, rfl⟩
    have hne : (G.filter fun e ↦ f e = f a).Nonempty :=
      ⟨a, Finset.mem_filter.mpr ⟨haG, rfl⟩⟩
    rw [card_image_eq_one_iff hne]
    intro hall
    have havG : a + v ∈ G := hGadd a haG v hvG
    have hfav : f (a + v) = f a := by rw [map_add, hfv, add_zero]
    have hga :=
      hall a (Finset.mem_filter.mpr ⟨haG, rfl⟩) (a + v) (Finset.mem_filter.mpr ⟨havG, hfav⟩)
    rw [map_add, hgv] at hga
    have h01 : (0 : ZMod 2) = 1 := by
      have h := congr_arg (fun x ↦ g a + x) hga
      simp [← add_assoc, CharTwo.add_self_eq_zero] at h
    exact zero_ne_one h01
  · push Not at hex
    have hfilt : (G.image f).filter (fun y ↦ ((G.filter fun e ↦ f e = y).image g).card = 1) =
        G.image f := by
      rw [Finset.filter_eq_self]
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨a₀, ha₀G, rfl⟩
      have hne : (G.filter fun e ↦ f e = f a₀).Nonempty :=
        ⟨a₀, Finset.mem_filter.mpr ⟨ha₀G, rfl⟩⟩
      rw [card_image_eq_one_iff hne]
      intro a ha b hb
      rcases Finset.mem_filter.mp ha with ⟨haG, hfa⟩
      rcases Finset.mem_filter.mp hb with ⟨hbG, hfb⟩
      have habG : a + b ∈ G := hGadd a haG b hbG
      have hfab : f (a + b) = 0 := by
        rw [map_add, hfa, hfb, ← map_add, hGself, map_zero]
      have hgab_ne1 : g (a + b) ≠ 1 := hex (a + b) habG hfab
      have hgab0 : g (a + b) = 0 := not_not.mp ((zmod2_ne_zero_iff_eq_one _).not.mpr hgab_ne1)
      rw [map_add] at hgab0
      have := congr_arg (fun x ↦ x + g b) hgab0
      simpa [add_assoc, CharTwo.add_self_eq_zero] using this
    rw [hfilt]

/-- On a finite subgroup `G` (over $\mathbb{F}_2$),
`(G.image f).card * (G.filter (f · = 0)).card = G.card`. -/
theorem card_image_mul_card_ker_subgroup {V β : Type*}
    [AddCommGroup V] [AddCommGroup β] [DecidableEq β]
    (G : Finset V) (hGadd : ∀ a ∈ G, ∀ b ∈ G, a + b ∈ G) (hGself : ∀ a : V, a + a = 0)
    (f : V →+ β) :
    (G.image f).card * (G.filter fun v ↦ f v = 0).card = G.card := by
  classical
  have hpart : G = (G.image f).biUnion fun y ↦ G.filter fun v ↦ f v = y := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
    constructor
    · intro hvG
      exact ⟨f v, ⟨v, hvG, rfl⟩, hvG, rfl⟩
    · rintro ⟨_, _, hvG, _⟩
      exact hvG
  have hcard_fiber : ∀ y ∈ G.image f,
      (G.filter fun v ↦ f v = y).card = (G.filter fun v ↦ f v = 0).card := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨a, haG, rfl⟩
    refine Finset.card_bij (fun v _ ↦ a + v) ?_ ?_ ?_
    · intro v hv
      rcases Finset.mem_filter.mp hv with ⟨hvG, hfv⟩
      refine Finset.mem_filter.mpr ⟨hGadd a haG v hvG, ?_⟩
      rw [map_add, hfv, ← map_add, hGself, map_zero]
    · intro v₁ _ v₂ _ heq
      have := congr_arg (fun x ↦ a + x) heq
      simpa [← add_assoc, hGself] using this
    · intro k hk
      rcases Finset.mem_filter.mp hk with ⟨hkG, hfk⟩
      refine ⟨a + k, Finset.mem_filter.mpr ⟨hGadd a haG k hkG, ?_⟩, ?_⟩
      · rw [map_add, hfk, add_zero]
      · rw [← add_assoc, hGself, zero_add]
  conv_rhs => rw [hpart]
  rw [Finset.card_biUnion]
  · rw [Finset.sum_congr rfl hcard_fiber, Finset.sum_const, smul_eq_mul]
  · intro y₁ _ y₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    exact hne ((Finset.mem_filter.mp hv1).2.symm.trans (Finset.mem_filter.mp hv2).2)

/-! ### 3. Counting Functions via `goodCosetCard` -/

private lemma card_filter_polyMod_eq {n c : ℕ} (hc : c ≤ 2 ^ n) (e : Fin (2 ^ n) → ZMod 2) :
    (Finset.univ.filter fun s : Fin (2 ^ n) → ZMod 2 ↦
      polyMod (2 ^ n - c) s = polyMod (2 ^ n - c) e).card = 2 ^ c := by
  rw [← card_subspaceLe hc]
  refine Finset.card_bij (fun s _ ↦ s + e) ?_ ?_ ?_
  · intro s hs
    have hpe := (Finset.mem_filter.mp hs).2
    rw [mem_subspaceLe, ← polyMod_eq_iff_linearComplexity_le hc]
    exact hpe
  · intro s₁ _ s₂ _ heq
    have := congr_arg (fun x ↦ x + e) heq
    simpa [add_assoc] using this
  · intro v hv
    rw [mem_subspaceLe] at hv
    refine ⟨v + e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · rw [polyMod_eq_iff_linearComplexity_le hc, add_assoc, add_self_zmod2, add_zero]
      exact hv
    · rw [add_assoc, add_self_zmod2, add_zero]

/-- For `c < 2 ^ n`, the number of even-weight ($L(s) < 2^n$) sequences with $L_k(s) \le c$ equals
$2^c \cdot |\mathrm{polyMod}_{2^n - c}(\mathrm{ballEven}(n, k))|$. -/
theorem card_lt_kError_le {n k c : ℕ} (hc : c < 2 ^ n) :
    (Finset.univ.filter fun s : Fin (2 ^ n) → ZMod 2 ↦
      linearComplexity s < 2 ^ n ∧ kErrorLinearComplexity k s ≤ c).card =
    2 ^ c * ((ballEven n k).image (polyMod (2 ^ n - c))).card := by
  have hcle : c ≤ 2 ^ n := hc.le
  have hset :
      (Finset.univ.filter fun s : Fin (2 ^ n) → ZMod 2 ↦
          linearComplexity s < 2 ^ n ∧ kErrorLinearComplexity k s ≤ c) =
        ((ballEven n k).image (polyMod (2 ^ n - c))).biUnion
          fun r ↦ Finset.univ.filter fun s : Fin (2 ^ n) → ZMod 2 ↦
            polyMod (2 ^ n - c) s = r := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_image,
      mem_ballEven, kErrorLinearComplexity_le_iff]
    constructor
    · rintro ⟨hs_lt, e, he_le, hse_le⟩
      have heven_s : Even (hammingNorm s) := (linearComplexity_lt_two_pow_iff_even s).mp hs_lt
      have heven_se : Even (hammingNorm (s + e)) :=
        (linearComplexity_lt_two_pow_iff_even (s + e)).mp (lt_of_le_of_lt hse_le hc)
      have heven_e : Even (hammingNorm e) := by
        have hpar : (hammingNorm (s + e) : ZMod 2) =
            (hammingNorm s : ZMod 2) + (hammingNorm e : ZMod 2) := by
          rw [← eval_one_seqPoly, ← eval_one_seqPoly, ← eval_one_seqPoly, seqPoly_add,
            Polynomial.eval_add]
        have hs0 : (hammingNorm s : ZMod 2) = 0 := by
          rw [ZMod.natCast_eq_zero_iff]; exact even_iff_two_dvd.mp heven_s
        have hse0 : (hammingNorm (s + e) : ZMod 2) = 0 := by
          rw [ZMod.natCast_eq_zero_iff]; exact even_iff_two_dvd.mp heven_se
        rw [hs0, hse0, zero_add] at hpar
        exact even_iff_two_dvd.mpr ((ZMod.natCast_eq_zero_iff _ _).mp hpar.symm)
      refine ⟨polyMod (2 ^ n - c) e, ⟨e, ⟨he_le, heven_e⟩, rfl⟩, ?_⟩
      exact (polyMod_eq_iff_linearComplexity_le hcle s e).mpr hse_le
    · rintro ⟨r, ⟨e, ⟨he_le, heven_e⟩, rfl⟩, hpe⟩
      have hse_le : linearComplexity (s + e) ≤ c :=
        (polyMod_eq_iff_linearComplexity_le hcle s e).mp hpe
      have heven_se : Even (hammingNorm (s + e)) :=
        (linearComplexity_lt_two_pow_iff_even (s + e)).mp (lt_of_le_of_lt hse_le hc)
      have heven_s : Even (hammingNorm s) := by
        have hpar : (hammingNorm (s + e) : ZMod 2) =
            (hammingNorm s : ZMod 2) + (hammingNorm e : ZMod 2) := by
          rw [← eval_one_seqPoly, ← eval_one_seqPoly, ← eval_one_seqPoly, seqPoly_add,
            Polynomial.eval_add]
        have he0 : (hammingNorm e : ZMod 2) = 0 := by
          rw [ZMod.natCast_eq_zero_iff]; exact even_iff_two_dvd.mp heven_e
        have hse0 : (hammingNorm (s + e) : ZMod 2) = 0 := by
          rw [ZMod.natCast_eq_zero_iff]; exact even_iff_two_dvd.mp heven_se
        rw [he0, hse0, add_zero] at hpar
        exact even_iff_two_dvd.mpr ((ZMod.natCast_eq_zero_iff _ _).mp hpar.symm)
      exact ⟨(linearComplexity_lt_two_pow_iff_even s).mpr heven_s, e, he_le, hse_le⟩
  rw [hset, Finset.card_biUnion]
  · have hfib : ∀ r ∈ (ballEven n k).image (polyMod (2 ^ n - c)),
        (Finset.univ.filter fun s : Fin (2 ^ n) → ZMod 2 ↦ polyMod (2 ^ n - c) s = r).card =
          2 ^ c := by
      intro r hr
      rcases Finset.mem_image.mp hr with ⟨e, _, rfl⟩
      exact card_filter_polyMod_eq hcle e
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]
  · intro r₁ _ r₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    exact hne ((Finset.mem_filter.mp hs1).2.symm.trans (Finset.mem_filter.mp hs2).2)

/-- For `c < 2 ^ n`, the number of odd-weight ($L(s) = 2^n$) sequences with $L_k(s) \le c$ equals
$2^c \cdot |\mathrm{polyMod}_{2^n - c}(\mathrm{ballOdd}(n, k))|$. -/
theorem card_eq_kError_le {n k c : ℕ} (hc : c < 2 ^ n) :
    (Finset.univ.filter fun s : Fin (2 ^ n) → ZMod 2 ↦
      linearComplexity s = 2 ^ n ∧ kErrorLinearComplexity k s ≤ c).card =
    2 ^ c * ((ballOdd n k).image (polyMod (2 ^ n - c))).card := by
  have hcle : c ≤ 2 ^ n := hc.le
  have hset :
      (Finset.univ.filter fun s : Fin (2 ^ n) → ZMod 2 ↦
          linearComplexity s = 2 ^ n ∧ kErrorLinearComplexity k s ≤ c) =
        ((ballOdd n k).image (polyMod (2 ^ n - c))).biUnion
          fun r ↦ Finset.univ.filter fun s : Fin (2 ^ n) → ZMod 2 ↦
            polyMod (2 ^ n - c) s = r := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_image,
      mem_ballOdd, kErrorLinearComplexity_le_iff]
    constructor
    · rintro ⟨hs_eq, e, he_le, hse_le⟩
      have hodd_s : Odd (hammingNorm s) := (lemma_2_1 s).mp hs_eq
      have heven_se : Even (hammingNorm (s + e)) :=
        (linearComplexity_lt_two_pow_iff_even (s + e)).mp (lt_of_le_of_lt hse_le hc)
      have hodd_e : Odd (hammingNorm e) := by
        have hpar : (hammingNorm (s + e) : ZMod 2) =
            (hammingNorm s : ZMod 2) + (hammingNorm e : ZMod 2) := by
          rw [← eval_one_seqPoly, ← eval_one_seqPoly, ← eval_one_seqPoly, seqPoly_add,
            Polynomial.eval_add]
        have hs1 : (hammingNorm s : ZMod 2) = 1 := by
          have hne : (hammingNorm s : ZMod 2) ≠ 0 := by
            rw [ne_eq, ZMod.natCast_eq_zero_iff, ← even_iff_two_dvd, Nat.not_even_iff_odd]
            exact hodd_s
          exact (zmod2_ne_zero_iff_eq_one _).mp hne
        have hse0 : (hammingNorm (s + e) : ZMod 2) = 0 := by
          rw [ZMod.natCast_eq_zero_iff]; exact even_iff_two_dvd.mp heven_se
        rw [hs1, hse0] at hpar
        have he1 : (hammingNorm e : ZMod 2) = 1 := by
          have := congr_arg (fun x ↦ (1 : ZMod 2) + x) hpar
          simpa [← add_assoc, CharTwo.add_self_eq_zero] using this.symm
        rw [← Nat.not_even_iff_odd, even_iff_two_dvd, ← ZMod.natCast_eq_zero_iff, he1]
        exact one_ne_zero
      refine ⟨polyMod (2 ^ n - c) e, ⟨e, ⟨he_le, hodd_e⟩, rfl⟩, ?_⟩
      exact (polyMod_eq_iff_linearComplexity_le hcle s e).mpr hse_le
    · rintro ⟨r, ⟨e, ⟨he_le, hodd_e⟩, rfl⟩, hpe⟩
      have hse_le : linearComplexity (s + e) ≤ c :=
        (polyMod_eq_iff_linearComplexity_le hcle s e).mp hpe
      have heven_se : Even (hammingNorm (s + e)) :=
        (linearComplexity_lt_two_pow_iff_even (s + e)).mp (lt_of_le_of_lt hse_le hc)
      have hodd_s : Odd (hammingNorm s) := by
        have hpar : (hammingNorm (s + e) : ZMod 2) =
            (hammingNorm s : ZMod 2) + (hammingNorm e : ZMod 2) := by
          rw [← eval_one_seqPoly, ← eval_one_seqPoly, ← eval_one_seqPoly, seqPoly_add,
            Polynomial.eval_add]
        have he1 : (hammingNorm e : ZMod 2) = 1 := by
          have hne : (hammingNorm e : ZMod 2) ≠ 0 := by
            rw [ne_eq, ZMod.natCast_eq_zero_iff, ← even_iff_two_dvd, Nat.not_even_iff_odd]
            exact hodd_e
          exact (zmod2_ne_zero_iff_eq_one _).mp hne
        have hse0 : (hammingNorm (s + e) : ZMod 2) = 0 := by
          rw [ZMod.natCast_eq_zero_iff]; exact even_iff_two_dvd.mp heven_se
        rw [he1, hse0] at hpar
        have hs1 : (hammingNorm s : ZMod 2) = 1 := by
          have := congr_arg (fun x ↦ x + (1 : ZMod 2)) hpar
          simpa [add_assoc, CharTwo.add_self_eq_zero] using this.symm
        rw [← Nat.not_even_iff_odd, even_iff_two_dvd, ← ZMod.natCast_eq_zero_iff, hs1]
        exact one_ne_zero
      exact ⟨(lemma_2_1 s).mpr hodd_s, e, he_le, hse_le⟩
  rw [hset, Finset.card_biUnion]
  · have hfib : ∀ r ∈ (ballOdd n k).image (polyMod (2 ^ n - c)),
        (Finset.univ.filter fun s : Fin (2 ^ n) → ZMod 2 ↦ polyMod (2 ^ n - c) s = r).card =
          2 ^ c := by
      intro r hr
      rcases Finset.mem_image.mp hr with ⟨e, _, rfl⟩
      exact card_filter_polyMod_eq hcle e
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]
  · intro r₁ _ r₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    exact hne ((Finset.mem_filter.mp hs1).2.symm.trans (Finset.mem_filter.mp hs2).2)

/-- At $L = 0$, `countKErrorLinearComplexityLt n k 0 = (ballEven n k).card`. -/
theorem countKErrorLinearComplexityLt_zero (n k : ℕ) :
    countKErrorLinearComplexityLt n k 0 = (ballEven n k).card := by
  have hpos : 0 < 2 ^ n := by positivity
  have h := card_lt_kError_le (n := n) (k := k) hpos
  have hfilt :
      (Finset.univ.filter fun s : Fin (2 ^ n) → ZMod 2 ↦
          linearComplexity s < 2 ^ n ∧ kErrorLinearComplexity k s = 0) =
        Finset.univ.filter fun s : Fin (2 ^ n) → ZMod 2 ↦
          linearComplexity s < 2 ^ n ∧ kErrorLinearComplexity k s ≤ 0 := by
    ext s; simp
  rw [countKErrorLinearComplexityLt_eq, hfilt, h, pow_zero, one_mul, Nat.sub_zero]
  refine Finset.card_image_of_injective _ fun e₁ e₂ heq ↦ ?_
  have hle := (polyMod_eq_iff_linearComplexity_le (Nat.zero_le (2 ^ n)) e₁ e₂).mp
    (by simpa using heq)
  have h0 : e₁ + e₂ = 0 := (linearComplexity_eq_zero_iff _).mp (Nat.eq_zero_of_le_zero hle)
  have := congr_arg (fun x ↦ x + e₂) h0
  simpa [add_assoc] using this

/-- At $L = 0$, `countKErrorLinearComplexityEq n k 0 = (ballOdd n k).card`. -/
theorem countKErrorLinearComplexityEq_zero (n k : ℕ) :
    countKErrorLinearComplexityEq n k 0 = (ballOdd n k).card := by
  have hpos : 0 < 2 ^ n := by positivity
  have h := card_eq_kError_le (n := n) (k := k) hpos
  have hfilt :
      (Finset.univ.filter fun s : Fin (2 ^ n) → ZMod 2 ↦
          linearComplexity s = 2 ^ n ∧ kErrorLinearComplexity k s = 0) =
        Finset.univ.filter fun s : Fin (2 ^ n) → ZMod 2 ↦
          linearComplexity s = 2 ^ n ∧ kErrorLinearComplexity k s ≤ 0 := by
    ext s; simp
  rw [countKErrorLinearComplexityEq_eq, hfilt, h, pow_zero, one_mul, Nat.sub_zero]
  refine Finset.card_image_of_injective _ fun e₁ e₂ heq ↦ ?_
  have hle := (polyMod_eq_iff_linearComplexity_le (Nat.zero_le (2 ^ n)) e₁ e₂).mp
    (by simpa using heq)
  have h0 : e₁ + e₂ = 0 := (linearComplexity_eq_zero_iff _).mp (Nat.eq_zero_of_le_zero hle)
  have := congr_arg (fun x ↦ x + e₂) h0
  simpa [add_assoc] using this

private lemma polyMod_succ_fiber_card_le_two {n d : ℕ}
    (B : Finset (Fin (2 ^ n) → ZMod 2)) (r : Polynomial (ZMod 2)) :
    ((B.filter fun e ↦ polyMod d e = r).image (polyMod (d + 1))).card ≤ 2 := by
  have hsub :
      (B.filter fun e ↦ polyMod d e = r).image (polyMod (d + 1)) ⊆
        {r, r + (1 + Polynomial.X) ^ d} := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨e, he, rfl⟩
    have hre : polyMod d e = r := (Finset.mem_filter.mp he).2
    have hmon_d : ((1 + Polynomial.X : Polynomial (ZMod 2)) ^ d).Monic := monic_one_add_X.pow d
    have hmon_d1 : ((1 + Polynomial.X : Polynomial (ZMod 2)) ^ (d + 1)).Monic :=
      monic_one_add_X.pow (d + 1)
    have hdvd_diff : (1 + Polynomial.X) ^ d ∣ polyMod (d + 1) e - r := by
      have h1 : (1 + Polynomial.X) ^ (d + 1) ∣ seqPoly e - polyMod (d + 1) e := by
        refine ⟨seqPoly e /ₘ ((1 + Polynomial.X) ^ (d + 1)), ?_⟩
        have hdm := Polynomial.modByMonic_add_div (seqPoly e) ((1 + Polynomial.X) ^ (d + 1))
        dsimp only [polyMod]
        exact (eq_sub_of_add_eq' hdm).symm
      have h2 : (1 + Polynomial.X) ^ d ∣ seqPoly e - r := by
        rw [← hre]
        refine ⟨seqPoly e /ₘ ((1 + Polynomial.X) ^ d), ?_⟩
        have hdm := Polynomial.modByMonic_add_div (seqPoly e) ((1 + Polynomial.X) ^ d)
        dsimp only [polyMod]
        exact (eq_sub_of_add_eq' hdm).symm
      have h1' : (1 + Polynomial.X) ^ d ∣ seqPoly e - polyMod (d + 1) e :=
        (pow_dvd_pow _ (Nat.le_succ d)).trans h1
      have hsub2 : polyMod (d + 1) e - r = (seqPoly e - r) - (seqPoly e - polyMod (d + 1) e) := by
        ring
      rw [hsub2]
      exact dvd_sub h2 h1'
    rcases hdvd_diff with ⟨q, hq⟩
    have hdeg_lt :
        (polyMod (d + 1) e - r).degree <
          ((1 + Polynomial.X : Polynomial (ZMod 2)) ^ (d + 1)).degree := by
      have h1 :
          (polyMod (d + 1) e).degree <
            ((1 + Polynomial.X : Polynomial (ZMod 2)) ^ (d + 1)).degree :=
        Polynomial.degree_modByMonic_lt _ hmon_d1
      have h2 : r.degree < ((1 + Polynomial.X : Polynomial (ZMod 2)) ^ (d + 1)).degree := by
        rw [← hre]
        refine lt_trans (Polynomial.degree_modByMonic_lt _ hmon_d) ?_
        rw [Polynomial.degree_eq_natDegree (one_add_X_pow_ne_zero d),
          Polynomial.degree_eq_natDegree (one_add_X_pow_ne_zero (d + 1)),
          natDegree_one_add_X_pow, natDegree_one_add_X_pow]
        exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_self d)
      exact lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt h1 h2)
    by_cases hq0 : q = 0
    · rw [hq0, mul_zero] at hq
      have : polyMod (d + 1) e = r := sub_eq_zero.mp hq
      simp [this]
    · have hqdeg : q.natDegree = 0 := by
        rw [hq, Polynomial.degree_eq_natDegree (mul_ne_zero (one_add_X_pow_ne_zero d) hq0),
          Polynomial.degree_eq_natDegree (one_add_X_pow_ne_zero (d + 1)),
          Polynomial.natDegree_mul (one_add_X_pow_ne_zero d) hq0,
          natDegree_one_add_X_pow, natDegree_one_add_X_pow] at hdeg_lt
        have hlt : d + q.natDegree < d + 1 := by exact_mod_cast hdeg_lt
        omega
      have hq1 : q = 1 := by
        have hC := Polynomial.eq_C_of_natDegree_eq_zero hqdeg
        have hc0 : q.coeff 0 ≠ 0 := by
          intro h0; exact hq0 (by rw [hC, h0, map_zero])
        rw [hC, (zmod2_ne_zero_iff_eq_one _).mp hc0, map_one]
      rw [hq1, mul_one] at hq
      have : polyMod (d + 1) e = r + (1 + Polynomial.X) ^ d := by
        have := congr_arg (fun x ↦ x + r) hq
        simpa [add_comm] using this
      simp [this]
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

/-- Master good-coset formula for $L(s) < 2^n$ and $1 \le c < 2^n$. -/
theorem countKErrorLinearComplexityLt_eq_goodCosetCard {n k c : ℕ}
    (hc1 : 1 ≤ c) (hc2 : c < 2 ^ n) :
    countKErrorLinearComplexityLt n k c =
      2 ^ (c - 1) *
        goodCosetCard (ballEven n k) (polyMod (2 ^ n - c)) (polyMod (2 ^ n - c + 1)) := by
  have h1 := card_lt_kError_le (n := n) (k := k) hc2
  have h2 := card_lt_kError_le (n := n) (k := k) (c := c - 1) (by omega)
  have hdiff :
      countKErrorLinearComplexityLt n k c +
        (Finset.univ.filter fun s : Fin (2 ^ n) → ZMod 2 ↦
          linearComplexity s < 2 ^ n ∧ kErrorLinearComplexity k s ≤ c - 1).card =
      (Finset.univ.filter fun s : Fin (2 ^ n) → ZMod 2 ↦
        linearComplexity s < 2 ^ n ∧ kErrorLinearComplexity k s ≤ c).card := by
    rw [countKErrorLinearComplexityLt_eq, ← Finset.card_union_of_disjoint]
    · congr 1
      ext s
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    · rw [Finset.disjoint_left]
      intro s hs1 hs2
      have h1' := (Finset.mem_filter.mp hs1).2.2
      have h2' := (Finset.mem_filter.mp hs2).2.2
      omega
  have hsub : 2 ^ n - (c - 1) = 2 ^ n - c + 1 := by omega
  rw [hsub] at h2
  have hpair_eq :
      ((ballEven n k).image fun e ↦ (polyMod (2 ^ n - c) e, polyMod (2 ^ n - c + 1) e)).card =
        ((ballEven n k).image (polyMod (2 ^ n - c + 1))).card := by
    refine Finset.card_bij (fun p _ ↦ p.2) ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_image.mp hp with ⟨e, he, rfl⟩
      exact Finset.mem_image_of_mem _ he
    · intro p₁ hp₁ p₂ hp₂ heq
      rcases Finset.mem_image.mp hp₁ with ⟨e₁, _, rfl⟩
      rcases Finset.mem_image.mp hp₂ with ⟨e₂, _, rfl⟩
      dsimp only at heq
      have hdvd1 : (1 + Polynomial.X) ^ (2 ^ n - c + 1) ∣ seqPoly (e₁ + e₂) :=
        (polyMod_eq_iff_dvd _ _ _).mp heq
      have hdvd0 : (1 + Polynomial.X) ^ (2 ^ n - c) ∣ seqPoly (e₁ + e₂) :=
        (pow_dvd_pow _ (Nat.le_succ _)).trans hdvd1
      exact Prod.ext ((polyMod_eq_iff_dvd _ _ _).mpr hdvd0) heq
    · intro q hq
      rcases Finset.mem_image.mp hq with ⟨e, he, rfl⟩
      exact ⟨(polyMod (2 ^ n - c) e, polyMod (2 ^ n - c + 1) e),
        Finset.mem_image_of_mem _ he, rfl⟩
  have htwo := two_mul_card_image_eq_add_goodCosetCard (ballEven n k)
    (polyMod (2 ^ n - c)) (polyMod (2 ^ n - c + 1))
    (fun r _ ↦ polyMod_succ_fiber_card_le_two (ballEven n k) r)
  rw [hpair_eq] at htwo
  have hpow : 2 ^ c = 2 ^ (c - 1) * 2 := by
    have : c = c - 1 + 1 := by omega
    conv_lhs => rw [this, pow_succ]
  rw [h1, h2, hpow, mul_assoc, htwo, mul_add] at hdiff
  omega

/-- Master good-coset formula for $L(s) = 2^n$ and $1 \le c < 2^n$. -/
theorem countKErrorLinearComplexityEq_eq_goodCosetCard {n k c : ℕ}
    (hc1 : 1 ≤ c) (hc2 : c < 2 ^ n) :
    countKErrorLinearComplexityEq n k c =
      2 ^ (c - 1) *
        goodCosetCard (ballOdd n k) (polyMod (2 ^ n - c)) (polyMod (2 ^ n - c + 1)) := by
  have h1 := card_eq_kError_le (n := n) (k := k) hc2
  have h2 := card_eq_kError_le (n := n) (k := k) (c := c - 1) (by omega)
  have hdiff :
      countKErrorLinearComplexityEq n k c +
        (Finset.univ.filter fun s : Fin (2 ^ n) → ZMod 2 ↦
          linearComplexity s = 2 ^ n ∧ kErrorLinearComplexity k s ≤ c - 1).card =
      (Finset.univ.filter fun s : Fin (2 ^ n) → ZMod 2 ↦
        linearComplexity s = 2 ^ n ∧ kErrorLinearComplexity k s ≤ c).card := by
    rw [countKErrorLinearComplexityEq_eq, ← Finset.card_union_of_disjoint]
    · congr 1
      ext s
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    · rw [Finset.disjoint_left]
      intro s hs1 hs2
      have h1' := (Finset.mem_filter.mp hs1).2.2
      have h2' := (Finset.mem_filter.mp hs2).2.2
      omega
  have hsub : 2 ^ n - (c - 1) = 2 ^ n - c + 1 := by omega
  rw [hsub] at h2
  have hpair_eq :
      ((ballOdd n k).image fun e ↦ (polyMod (2 ^ n - c) e, polyMod (2 ^ n - c + 1) e)).card =
        ((ballOdd n k).image (polyMod (2 ^ n - c + 1))).card := by
    refine Finset.card_bij (fun p _ ↦ p.2) ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_image.mp hp with ⟨e, he, rfl⟩
      exact Finset.mem_image_of_mem _ he
    · intro p₁ hp₁ p₂ hp₂ heq
      rcases Finset.mem_image.mp hp₁ with ⟨e₁, _, rfl⟩
      rcases Finset.mem_image.mp hp₂ with ⟨e₂, _, rfl⟩
      dsimp only at heq
      have hdvd1 : (1 + Polynomial.X) ^ (2 ^ n - c + 1) ∣ seqPoly (e₁ + e₂) :=
        (polyMod_eq_iff_dvd _ _ _).mp heq
      have hdvd0 : (1 + Polynomial.X) ^ (2 ^ n - c) ∣ seqPoly (e₁ + e₂) :=
        (pow_dvd_pow _ (Nat.le_succ _)).trans hdvd1
      exact Prod.ext ((polyMod_eq_iff_dvd _ _ _).mpr hdvd0) heq
    · intro q hq
      rcases Finset.mem_image.mp hq with ⟨e, he, rfl⟩
      exact ⟨(polyMod (2 ^ n - c) e, polyMod (2 ^ n - c + 1) e),
        Finset.mem_image_of_mem _ he, rfl⟩
  have htwo := two_mul_card_image_eq_add_goodCosetCard (ballOdd n k)
    (polyMod (2 ^ n - c)) (polyMod (2 ^ n - c + 1))
    (fun r _ ↦ polyMod_succ_fiber_card_le_two (ballOdd n k) r)
  rw [hpair_eq] at htwo
  have hpow : 2 ^ c = 2 ^ (c - 1) * 2 := by
    have : c = c - 1 + 1 := by omega
    conv_lhs => rw [this, pow_succ]
  rw [h1, h2, hpow, mul_assoc, htwo, mul_add] at hdiff
  omega

end Papers.arxiv_1112_6047
