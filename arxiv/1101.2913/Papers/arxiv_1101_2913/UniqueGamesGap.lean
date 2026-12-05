module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Punyashloka Biswal, "Hypercontractivity and
   its applications", arXiv:1101.2913, https://arxiv.org/abs/1101.2913. Original paper copyright
   (c) 2011 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.BooleanAnalysis.Noise
public import CslibFrontier.Foundations.Data.BitString.Parity
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Foundations.BooleanAnalysis.Fourier
import CslibFrontier.Foundations.BooleanAnalysis.SmallSetExpansion
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Khot–Vishnoi Unique Label Cover SDP Soundness

This module formalizes Section 5.2 of Punyashloka Biswal,
*"Hypercontractivity and its applications"* (`arXiv:1101.2913`, `main.tex:785–819`):

* The quotient vertex set `Quotient (kvSetoid k)` (`V = Ṽ / L`), coset-induced equivariant
  labeling `kvInducedLabeling`, and labeling value `kvLabelingValue`.
* `khot_vishnoi_soundness` and `khot_vishnoi_soundness_quotient`: every coset labeling of the
  `ρ = 1 - 2η` Khot–Vishnoi Unique Label Cover instance satisfies at most a `1 / 2^(η k)` fraction
  of edges, proved via Small-Set Expansion (`Cslib.BitString.noiseStability_indicator_le`).
-/

public section

namespace Papers.arxiv_1101_2913

open Finset Cslib Cslib.BitString
open scoped BigOperators

/-- Action of a Walsh character `S : Finset (Fin k)` on a Boolean function
`h : (Fin k → Bool) → Bool` by pointwise XOR with `parityOn S` (corresponding to pointwise
multiplication by `χ_S` in `±1` signs, `main.tex:790–792`). -/
@[expose] def kvShift {k : ℕ} (S : Finset (Fin k)) (h : (Fin k → Bool) → Bool) :
    (Fin k → Bool) → Bool :=
  fun x ↦ xor (h x) (parityOn S x)

/-- Shifting by `S` after `T` equals shifting by `symmDiff S T`. -/
public theorem kvShift_symmDiff {k : ℕ} (S T : Finset (Fin k)) (h : (Fin k → Bool) → Bool) :
    kvShift S (kvShift T h) = kvShift (symmDiff S T) h := by
  ext x
  have hpar : parityOn (symmDiff S T) x = xor (parityOn S x) (parityOn T x) := by
    have h1 := chi_mul_chi (R := ℝ) S T x
    rw [chi_eq_neg_one_pow_parityOn, chi_eq_neg_one_pow_parityOn,
      chi_eq_neg_one_pow_parityOn] at h1
    cases hS : parityOn S x <;> cases hT : parityOn T x <;>
      cases hST : parityOn (symmDiff S T) x <;> simp_all <;> norm_num at h1
  simp only [kvShift, hpar]
  cases h x <;> cases parityOn S x <;> cases parityOn T x <;> rfl

/-- Shifting by the empty set is the identity. -/
public theorem kvShift_empty {k : ℕ} (h : (Fin k → Bool) → Bool) :
    kvShift (∅ : Finset (Fin k)) h = h := by
  ext x
  simp [kvShift, parityOn]

/-- Shifting by `⊥` is the identity. -/
public theorem kvShift_bot {k : ℕ} (h : (Fin k → Bool) → Bool) :
    kvShift (⊥ : Finset (Fin k)) h = h :=
  kvShift_empty h

/-- Equivalence relation defining the Khot–Vishnoi quotient vertex set `V = Ṽ / L`
(`main.tex:792`): `h₁ ~ h₂` iff `h₂ = kvShift S h₁` for some `S : Finset (Fin k)`. -/
@[expose] def kvSetoid (k : ℕ) : Setoid ((Fin k → Bool) → Bool) where
  r h₁ h₂ := ∃ S : Finset (Fin k), h₂ = kvShift S h₁
  iseqv :=
    { refl := fun h ↦ ⟨∅, (kvShift_empty h).symm⟩
      symm := fun ⟨S, h⟩ ↦ ⟨S, by rw [h, kvShift_symmDiff, symmDiff_self, kvShift_bot]⟩
      trans := fun ⟨S, h1⟩ ⟨T, h2⟩ ↦ ⟨symmDiff T S, by rw [h2, h1, kvShift_symmDiff]⟩ }

/-- Induced equivariant labeling `R̃ : Ṽ → L` (`main.tex:808–809`) from a coset labeling
`R : Quotient (kvSetoid k) → Finset (Fin k)`. -/
@[expose] noncomputable def kvInducedLabeling {k : ℕ}
    (R : Quotient (kvSetoid k) → Finset (Fin k)) (h : (Fin k → Bool) → Bool) : Finset (Fin k) :=
  let c : Quotient (kvSetoid k) := Quotient.mk (kvSetoid k) h
  let S : Finset (Fin k) := Classical.choose (Quotient.exact (Quotient.out_eq c))
  symmDiff (R c) S

/-- Equivariance property of any coset-induced labeling `R̃(h · χ_S) = R̃(h) · χ_S`
(`main.tex:808–809`). -/
@[expose] def IsKVEquivariant {k : ℕ} (Rtilde : ((Fin k → Bool) → Bool) → Finset (Fin k)) : Prop :=
  ∀ (h : (Fin k → Bool) → Bool) (S : Finset (Fin k)),
    Rtilde (kvShift S h) = symmDiff (Rtilde h) S

private theorem parityOn_injective {k : ℕ} :
    Function.Injective (fun S : Finset (Fin k) ↦ fun x : Fin k → Bool ↦ parityOn S x) := by
  intro S T h
  have hchi : chi ℝ S = chi ℝ T := by
    ext x
    have hx : parityOn S x = parityOn T x := congr_fun h x
    rw [chi_eq_neg_one_pow_parityOn, chi_eq_neg_one_pow_parityOn, hx]
  have h1 := expect_chi_mul_chi (ι := Fin k) S T
  have h2 := expect_chi_mul_chi (ι := Fin k) S S
  rw [← hchi] at h1
  by_contra hne
  simp only [hne, ↓reduceIte] at h1
  simp only [↓reduceIte] at h2
  linarith

private theorem kvShift_injective {k : ℕ} (h : (Fin k → Bool) → Bool) :
    Function.Injective (fun S : Finset (Fin k) ↦ kvShift S h) := by
  intro S T heq
  apply parityOn_injective
  ext x
  have hx := congr_fun heq x
  simp only [kvShift] at hx
  cases h x <;> cases parityOn S x <;> cases parityOn T x <;> simp_all

/-- Every coset labeling `R : V → L` induces a `kvShift`-equivariant labeling `R̃ : Ṽ → L`
(`main.tex:808–809`). -/
public theorem isKVEquivariant_kvInducedLabeling {k : ℕ}
    (R : Quotient (kvSetoid k) → Finset (Fin k)) :
    IsKVEquivariant (kvInducedLabeling R) := by
  intro h T
  let c : Quotient (kvSetoid k) := Quotient.mk (kvSetoid k) h
  have hc_eq : Quotient.mk (kvSetoid k) (kvShift T h) = c :=
    Quotient.sound ⟨T, by rw [kvShift_symmDiff, symmDiff_self, kvShift_bot]⟩
  simp only [kvInducedLabeling]
  set S₁ := Classical.choose (Quotient.exact (Quotient.out_eq c))
  have hS₁ : h = kvShift S₁ c.out :=
    Classical.choose_spec (Quotient.exact (Quotient.out_eq c))
  set S₂ :=
    Classical.choose (Quotient.exact (Quotient.out_eq (Quotient.mk (kvSetoid k) (kvShift T h))))
  have hS₂ : kvShift T h = kvShift S₂ (Quotient.mk (kvSetoid k) (kvShift T h)).out :=
    Classical.choose_spec
      (Quotient.exact (Quotient.out_eq (Quotient.mk (kvSetoid k) (kvShift T h))))
  rw [hc_eq] at hS₂
  have hshift_eq : kvShift (symmDiff T S₁) c.out = kvShift S₂ c.out := by
    rw [← kvShift_symmDiff, ← hS₁, hS₂]
  have hS₂_eq : S₂ = symmDiff T S₁ := (kvShift_injective c.out hshift_eq).symm
  have hR_eq : symmDiff (R c) S₂ = symmDiff (symmDiff (R c) S₁) T := by
    rw [hS₂_eq, symmDiff_comm T S₁, symmDiff_assoc]
  have hgoal_eq :
      symmDiff (R (Quotient.mk (kvSetoid k) (kvShift T h))) S₂ =
        symmDiff (symmDiff (R c) S₁) T := by
    rw [hc_eq]
    exact hR_eq
  exact hgoal_eq

/-- Value (fraction of satisfied edges) of a labeling `R̃ : Ṽ → L` in the Khot–Vishnoi
`ρ`-correlated Unique Label Cover instance (`main.tex:809–815`). -/
@[expose] noncomputable def kvLabelingValue {k : ℕ} (ρ : ℝ)
    (Rtilde : ((Fin k → Bool) → Bool) → Finset (Fin k)) : ℝ :=
  ∑ S : Finset (Fin k),
    noiseStability ρ
      (({h : (Fin k → Bool) → Bool | Rtilde h = S}).indicator
        (1 : ((Fin k → Bool) → Bool) → ℝ))

/-- **Section 5.2 (Khot–Vishnoi Unique Label Cover soundness, `main.tex:785–819`)**:
for any `k : ℕ`, `η ∈ [0, 1 / 2]` (`ρ = 1 - 2 η`), and any coset-equivariant labeling
`R̃ : ((Fin k → Bool) → Bool) → Finset (Fin k)` (in particular `kvInducedLabeling R`),
the fraction of satisfied edges is at most `1 / 2 ^ (η * k)`. -/
public theorem khot_vishnoi_soundness {k : ℕ} {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 2)
    {Rtilde : ((Fin k → Bool) → Bool) → Finset (Fin k)} (heq : IsKVEquivariant Rtilde) :
    kvLabelingValue (1 - 2 * η) Rtilde ≤ 1 / (2 : ℝ) ^ (η * (k : ℝ)) := by
  set ρ : ℝ := 1 - 2 * η
  have hρ0 : 0 ≤ ρ := by linarith
  have hρ1 : ρ ≤ 1 := by linarith
  have h1mη_pos : 0 < 1 - η := by linarith
  -- Every label `S` appears with exact uniform fraction `1 / 2 ^ k` (`main.tex:812–813`)
  have hvol (S : Finset (Fin k)) :
      (𝔼 h : (Fin k → Bool) → Bool,
          ({h | Rtilde h = S} : Set ((Fin k → Bool) → Bool)).indicator
            (1 : ((Fin k → Bool) → Bool) → ℝ) h) =
        1 / (2 : ℝ) ^ k := by
    have hshift_eq (T : Finset (Fin k)) :
        (𝔼 h : (Fin k → Bool) → Bool,
            ({h | Rtilde h = S} : Set ((Fin k → Bool) → Bool)).indicator
              (1 : ((Fin k → Bool) → Bool) → ℝ) (kvShift T h)) =
          𝔼 h : (Fin k → Bool) → Bool,
            ({h | Rtilde h = S} : Set ((Fin k → Bool) → Bool)).indicator
              (1 : ((Fin k → Bool) → Bool) → ℝ) h := by
      let e : ((Fin k → Bool) → Bool) ≃ ((Fin k → Bool) → Bool) :=
        { toFun := kvShift T
          invFun := kvShift T
          left_inv := fun h ↦ by rw [kvShift_symmDiff, symmDiff_self, kvShift_bot]
          right_inv := fun h ↦ by rw [kvShift_symmDiff, symmDiff_self, kvShift_bot] }
      exact Fintype.expect_equiv e _ _ fun _ ↦ rfl
    have hsum_one :
        (∑ T : Finset (Fin k),
            𝔼 h : (Fin k → Bool) → Bool,
              ({h | Rtilde h = S} : Set ((Fin k → Bool) → Bool)).indicator
                (1 : ((Fin k → Bool) → Bool) → ℝ) (kvShift T h)) = 1 := by
      rw [← Finset.expect_sum_comm]
      have hinner (h : (Fin k → Bool) → Bool) :
          (∑ T : Finset (Fin k),
              ({h | Rtilde h = S} : Set ((Fin k → Bool) → Bool)).indicator
                (1 : ((Fin k → Bool) → Bool) → ℝ) (kvShift T h)) = 1 := by
        rw [Finset.sum_eq_single (symmDiff (Rtilde h) S)]
        · have hmem : Rtilde (kvShift (symmDiff (Rtilde h) S) h) = S := by
            rw [heq, symmDiff_symmDiff_cancel_left]
          simp [Set.indicator_of_mem, hmem]
        · intro T _ hTne
          have hnot : Rtilde (kvShift T h) ≠ S := by
            intro heqT
            rw [heq] at heqT
            apply hTne
            have h1 := congr_arg (symmDiff (Rtilde h)) heqT
            simpa [symmDiff_symmDiff_cancel_left] using h1
          simp [Set.indicator_of_notMem, hnot]
        · intro h'; exact absurd (Finset.mem_univ _) h'
      simp_rw [hinner]
      exact Finset.expect_const Finset.univ_nonempty 1
    simp_rw [hshift_eq, Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at hsum_one
    rw [eq_div_iff (by positivity : (2 : ℝ) ^ k ≠ 0)]
    linarith
  -- Apply Small-Set Expansion (`noiseStability_indicator_le`) to each label `S` and sum over `S`
  rw [kvLabelingValue]
  calc (∑ S : Finset (Fin k),
          noiseStability ρ
            (({h | Rtilde h = S} : Set ((Fin k → Bool) → Bool)).indicator
              (1 : ((Fin k → Bool) → Bool) → ℝ)))
      ≤ ∑ S : Finset (Fin k),
          (𝔼 h : (Fin k → Bool) → Bool,
            ({h | Rtilde h = S} : Set ((Fin k → Bool) → Bool)).indicator
              (1 : ((Fin k → Bool) → Bool) → ℝ) h) ^ (2 / (1 + ρ)) :=
        Finset.sum_le_sum fun S _ ↦ noiseStability_indicator_le hρ0 hρ1 _
    _ = (2 : ℝ) ^ k * (1 / (2 : ℝ) ^ k) ^ (2 / (1 + ρ)) := by
        simp_rw [hvol, Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    _ = (2 : ℝ) ^ (-(η / (1 - η) * (k : ℝ))) := by
        have h1pr : 1 + ρ = 2 * (1 - η) := by simp only [ρ]; ring
        rw [one_div, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
          ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1
        rw [h1pr]
        field_simp [h1mη_pos.ne']
        ring
    _ ≤ (2 : ℝ) ^ (-(η * (k : ℝ))) := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have hle : η ≤ η / (1 - η) := by
          rw [le_div_iff₀ h1mη_pos]
          nlinarith
        have hmul := mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg k)
        linarith
    _ = 1 / (2 : ℝ) ^ (η * (k : ℝ)) := by
        rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), one_div]

/-- Corollary for any coset labeling `R : Quotient (kvSetoid k) → Finset (Fin k)`
(`main.tex:808`). -/
public theorem khot_vishnoi_soundness_quotient {k : ℕ} {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 2)
    (R : Quotient (kvSetoid k) → Finset (Fin k)) :
    kvLabelingValue (1 - 2 * η) (kvInducedLabeling R) ≤ 1 / (2 : ℝ) ^ (η * (k : ℝ)) :=
  khot_vishnoi_soundness hη0 hη1 (isKVEquivariant_kvInducedLabeling R)

end Papers.arxiv_1101_2913
