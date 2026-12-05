module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yutaka Shikano, Hosho Katsura, "Notes on
   Inhomogeneous Quantum Walks", arXiv:1104.2010 (v1), https://arxiv.org/abs/1104.2010, DOI:
   https://doi.org/10.1063/1.3630169. Original paper copyright (c) 2011 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Discrete-Time Quantum Walks with Inhomogeneous Coins: Core Definitions

Formalizes the Hilbert spaces, local unitary coin operators, shift operator, one-step evolution
operators `WC` and `CW`, position probability distributions, rescaled position laws, and the
inhomogeneous trigonometric coin family `C(α, θ)` of Yutaka Shikano and Hosho Katsura,
*Notes on Inhomogeneous Quantum Walks* (`arXiv:1104.2010v1`).

## Main declarations

- `Papers.arxiv_1104_2010.Chirality`: two-dimensional coin basis labels `L` and `R`.
- `Papers.arxiv_1104_2010.PositionHilbert`, `CoinHilbert`, `WalkHilbert`: canonical `ℓ²` and
  Euclidean Hilbert spaces for position, coin, and joint walker degrees of freedom.
- `Papers.arxiv_1104_2010.IsSiteUnitaryCoin` and `isSiteUnitaryCoin_iff_mem_unitaryGroup`:
  equivalence between the paper's sitewise coefficient relations and membership in `U(2)`.
- `Papers.arxiv_1104_2010.coinOperator`, `shiftOperator`, `evolutionWC`, `evolutionCW`:
  unitary coin, shift, and one-step evolution operators on `WalkHilbert`.
- `Papers.arxiv_1104_2010.posProb`, `posPMF`, `scaledPosLaw`: position distribution at step `t`
  and law of the rescaled position `X_t / t^η` in `MeasureTheory.ProbabilityMeasure ℝ`.
- `Papers.arxiv_1104_2010.inhomLocalUnitary`, `inhomCoin`, `inhomWalkWC`, `inhomWalkCW`:
  the inhomogeneous Aubry–André-type coin and walk operators parameterized by `(α, θ)`.

## Source correspondence

- Lines 46–68 (Eqs. (1)–(3)): Hilbert space `ℋ_p ⊗ ℋ_c`, general coin `C`, shift `W`,
  `U = WC`, site unitarity relations, and position distribution `Pr(n; t)`.
- Lines 72–82 (Eq. (4)): inhomogeneous coin `C(α, θ)` and local matrices `Ĉ_n(α, θ)`.
- Lines 128–141 (Eq. (7)): spectral equivalence of `WC` and `CW` and one-step
  coordinate recurrence of `CW`.

## Formalization notes

See `README.md#formalization-notes` for statement discrepancies in later sections; none in the
core operator and probability definitions formalized here.
-/

public section

namespace Papers.arxiv_1104_2010

open scoped Real ENNReal ComplexConjugate BoundedContinuousFunction
open MeasureTheory Filter Topology

/-- Two-state chirality basis labels `L` and `R` spanning the coin space `ℋ_c`. -/
inductive Chirality : Type
  | L : Chirality
  | R : Chirality
  deriving DecidableEq, Repr

/-- Finite enumeration `{L, R}` of `Chirality`. -/
instance instFintypeChirality : Fintype Chirality where
  elems := {Chirality.L, Chirality.R}
  complete x := by cases x <;> simp

private lemma univ_chirality :
    (Finset.univ : Finset Chirality) = {Chirality.L, Chirality.R} := by
  ext x
  cases x <;> simp

private lemma sum_chirality {M : Type*} [AddCommMonoid M] (f : Chirality → M) :
    ∑ ξ : Chirality, f ξ = f Chirality.L + f Chirality.R := by
  rw [univ_chirality, Finset.sum_pair (by decide)]

private lemma lp_norm_sq_eq {α : Type*} {E : α → Type*} [∀ i, NormedAddCommGroup (E i)]
    (f : lp E 2) :
    ‖f‖ ^ 2 = ∑' i : α, ‖f i‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) f
  simpa [ENNReal.toReal_ofNat, Real.rpow_two] using h

private lemma lp_summable_sq {α : Type*} {E : α → Type*} [∀ i, NormedAddCommGroup (E i)]
    (f : lp E 2) :
    Summable (fun i : α ↦ ‖f i‖ ^ 2) := by
  have h := (lp.memℓp f).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  simpa [ENNReal.toReal_ofNat, Real.rpow_two] using h

/-- Position Hilbert space `ℋ_p = ℓ²(ℤ, ℂ)`. -/
abbrev PositionHilbert : Type := lp (fun _ : ℤ ↦ ℂ) 2

/-- Two-dimensional coin Hilbert space `ℋ_c = ℂ²` indexed by `Chirality`. -/
abbrev CoinHilbert : Type := EuclideanSpace ℂ Chirality

/-- Joint walker Hilbert space `ℋ = ℓ²(ℤ × {L, R}, ℂ) ≅ ℋ_p ⊗̂ ℋ_c`. -/
abbrev WalkHilbert : Type := lp (fun _ : ℤ × Chirality ↦ ℂ) 2

private lemma hasSum_walkHilbert_fiber (ψ : WalkHilbert) :
    HasSum (fun n : ℤ ↦ ∑ ξ : Chirality, ‖ψ (n, ξ)‖ ^ 2) (‖ψ‖ ^ 2) := by
  have htot : HasSum (fun p : ℤ × Chirality ↦ ‖ψ p‖ ^ 2) (‖ψ‖ ^ 2) := by
    rw [lp_norm_sq_eq ψ]
    exact (lp_summable_sq ψ).hasSum
  exact htot.prod_fiberwise fun n ↦ hasSum_fintype (fun ξ ↦ ‖ψ (n, ξ)‖ ^ 2)

/-- Basis state `|L⟩ = (1, 0)ᵀ` of the coin Hilbert space `ℋ_c`. -/
noncomputable def coinKetL : CoinHilbert := EuclideanSpace.single Chirality.L 1

/-- Basis state `|R⟩ = (0, 1)ᵀ` of the coin Hilbert space `ℋ_c`. -/
noncomputable def coinKetR : CoinHilbert := EuclideanSpace.single Chirality.R 1

/-- Position basis state `|n⟩ ∈ ℋ_p` at lattice site `n ∈ ℤ`. -/
noncomputable def posKet (n : ℤ) : PositionHilbert := lp.single 2 n 1

/-- Joint orthonormal basis state `|n, ξ⟩ = |n⟩ ⊗ |ξ⟩ ∈ ℋ`. -/
noncomputable def walkKet (n : ℤ) (ξ : Chirality) : WalkHilbert := lp.single 2 (n, ξ) 1

@[simp]
lemma walkKet_apply_self (n : ℤ) (ξ : Chirality) : walkKet n ξ (n, ξ) = 1 := by
  simp [walkKet]

lemma walkKet_apply (n m : ℤ) (ξ ζ : Chirality) :
    walkKet n ξ (m, ζ) = if m = n ∧ ζ = ξ then 1 else 0 := by
  unfold walkKet
  rw [lp.single_apply]
  by_cases h : (m, ζ) = (n, ξ)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    simp
  · have h' : ¬ (m = n ∧ ζ = ξ) := fun ⟨hm, hζ⟩ ↦ h (Prod.ext hm hζ)
    rw [Pi.single_eq_of_ne h]
    simp [h']

/-- Inner product `<n, ξ | ψ>` extracts the `(n, ξ)` coordinate of `ψ ∈ WalkHilbert`. -/
@[simp]
lemma inner_walkKet (n : ℤ) (ξ : Chirality) (ψ : WalkHilbert) :
    inner ℂ (walkKet n ξ) ψ = ψ (n, ξ) := by
  rw [lp.inner_eq_tsum]
  rw [tsum_eq_single (n, ξ)]
  · simp [walkKet]
  · intro p hp
    have h0 : walkKet n ξ p = 0 := by
      unfold walkKet
      exact lp.single_apply_ne 2 (n, ξ) 1 hp
    simp [h0]

/-- Isometric embedding `φ ↦ |n, φ⟩` placing coin state `φ ∈ CoinHilbert` at site `n ∈ ℤ`. -/
noncomputable def siteKet (n : ℤ) (φ : CoinHilbert) : WalkHilbert :=
  φ.ofLp Chirality.L • walkKet n Chirality.L + φ.ofLp Chirality.R • walkKet n Chirality.R

/-- Localized initial walker state `|0, φ⟩ ∈ WalkHilbert` at the origin `n = 0`. -/
noncomputable def originKet (φ : CoinHilbert) : WalkHilbert := siteKet 0 φ

lemma siteKet_def (n : ℤ) (φ : CoinHilbert) :
    siteKet n φ =
      φ.ofLp Chirality.L • walkKet n Chirality.L +
        φ.ofLp Chirality.R • walkKet n Chirality.R := by
  rfl

lemma originKet_def (φ : CoinHilbert) : originKet φ = siteKet 0 φ := by
  rfl

@[simp]
lemma siteKet_apply (n : ℤ) (φ : CoinHilbert) (m : ℤ) (ξ : Chirality) :
    siteKet n φ (m, ξ) = if m = n then φ.ofLp ξ else 0 := by
  unfold siteKet
  simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, walkKet_apply]
  cases ξ <;> by_cases hm : m = n <;> simp [hm]

@[simp]
lemma originKet_apply (φ : CoinHilbert) (m : ℤ) (ξ : Chirality) :
    originKet φ (m, ξ) = if m = 0 then φ.ofLp ξ else 0 :=
  siteKet_apply 0 φ m ξ

lemma norm_coinHilbert_sq (φ : CoinHilbert) :
    ‖φ‖ ^ 2 = ‖φ.ofLp Chirality.L‖ ^ 2 + ‖φ.ofLp Chirality.R‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, sum_chirality]

@[simp]
lemma norm_siteKet (n : ℤ) (φ : CoinHilbert) : ‖siteKet n φ‖ = ‖φ‖ := by
  have hsq : ‖siteKet n φ‖ ^ 2 = ‖φ‖ ^ 2 := by
    have hfib := hasSum_walkHilbert_fiber (siteKet n φ)
    rw [← hfib.tsum_eq, tsum_eq_single n]
    · rw [sum_chirality]
      simp [norm_coinHilbert_sq]
    · intro m hm
      rw [sum_chirality]
      simp [hm]
  nlinarith [norm_nonneg (siteKet n φ), norm_nonneg φ]

@[simp]
lemma norm_originKet (φ : CoinHilbert) : ‖originKet φ‖ = ‖φ‖ :=
  norm_siteKet 0 φ

private noncomputable def toLpCoinAux (ψ : WalkHilbert) : lp (fun _ : ℤ ↦ CoinHilbert) 2 :=
  ⟨fun n ↦ WithLp.toLp 2 (fun ξ ↦ ψ (n, ξ)), by
    change Memℓp (fun n : ℤ ↦ (WithLp.toLp 2 (fun ξ ↦ ψ (n, ξ)) : CoinHilbert)) 2
    rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    have hfib := (hasSum_walkHilbert_fiber ψ).summable
    convert hfib using 1
    ext n
    exact EuclideanSpace.norm_sq_eq _⟩

private noncomputable def ofLpCoinAux (Φ : lp (fun _ : ℤ ↦ CoinHilbert) 2) : WalkHilbert :=
  ⟨fun p ↦ (Φ p.1).ofLp p.2, by
    change Memℓp (fun p : ℤ × Chirality ↦ (Φ p.1).ofLp p.2) 2
    rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    have hΦ := lp_summable_sq Φ
    refine (summable_prod_of_nonneg (fun _ ↦ sq_nonneg _)).2 ⟨fun _ ↦ Summable.of_finite, ?_⟩
    convert hΦ using 1
    ext n
    rw [tsum_fintype]
    exact (EuclideanSpace.norm_sq_eq (Φ n)).symm⟩

/-- Canonical unitary isomorphism between `WalkHilbert = ℓ²(ℤ × Chirality, ℂ)` and the
position-indexed `ℓ²`-sum `ℓ²(ℤ, CoinHilbert)`. -/
noncomputable def walkSpaceEquivLpCoin : WalkHilbert ≃ₗᵢ[ℂ] lp (fun _ : ℤ ↦ CoinHilbert) 2 where
  toFun := toLpCoinAux
  map_add' _ _ := by ext n ξ; rfl
  map_smul' _ _ := by ext n ξ; rfl
  invFun := ofLpCoinAux
  left_inv _ := by ext ⟨n, ξ⟩; rfl
  right_inv _ := by ext n ξ; rfl
  norm_map' ψ := by
    change ‖toLpCoinAux ψ‖ = ‖ψ‖
    have hsq : ‖toLpCoinAux ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [lp_norm_sq_eq, ← (hasSum_walkHilbert_fiber ψ).tsum_eq]
      congr 1
      ext n
      exact EuclideanSpace.norm_sq_eq (toLpCoinAux ψ n)
    nlinarith [norm_nonneg (toLpCoinAux ψ), norm_nonneg ψ]

/-- `2 × 2` local coin matrix `[[a_n, b_n], [c_n, d_n]]` in the `(|L⟩, |R⟩)` basis. -/
def localCoinMatrix (a b c d : ℤ → ℂ) (n : ℤ) : Matrix Chirality Chirality ℂ
  | Chirality.L, Chirality.L => a n
  | Chirality.L, Chirality.R => b n
  | Chirality.R, Chirality.L => c n
  | Chirality.R, Chirality.R => d n

@[simp]
lemma localCoinMatrix_LL (a b c d : ℤ → ℂ) (n : ℤ) :
    localCoinMatrix a b c d n Chirality.L Chirality.L = a n := by rfl

@[simp]
lemma localCoinMatrix_LR (a b c d : ℤ → ℂ) (n : ℤ) :
    localCoinMatrix a b c d n Chirality.L Chirality.R = b n := by rfl

@[simp]
lemma localCoinMatrix_RL (a b c d : ℤ → ℂ) (n : ℤ) :
    localCoinMatrix a b c d n Chirality.R Chirality.L = c n := by rfl

@[simp]
lemma localCoinMatrix_RR (a b c d : ℤ → ℂ) (n : ℤ) :
    localCoinMatrix a b c d n Chirality.R Chirality.R = d n := by rfl

/-- Exact sitewise coefficient relations for the coin operator `C` stated in lines 62–63 of
`arXiv:1104.2010v1`, with determinant `Δ_n = a_n d_n - b_n c_n`. -/
def IsSiteUnitaryCoin (a b c d : ℤ → ℂ) : Prop :=
  ∀ n : ℤ,
    let Δ := a n * d n - b n * c n
    ‖a n‖ ^ 2 + ‖c n‖ ^ 2 = 1 ∧
      a n * star (b n) + c n * star (d n) = 0 ∧
      c n = -Δ * star (b n) ∧
      d n = Δ * star (a n) ∧
      ‖Δ‖ = 1

private lemma mul_star_self_eq_norm_sq (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma star_mul_self_eq_norm_sq (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, mul_star_self_eq_norm_sq]

/-- Equivalence between the sitewise coefficient relations of lines 62–63 and membership of each
local `2 × 2` coin matrix in `Matrix.unitaryGroup Chirality ℂ`. -/
theorem isSiteUnitaryCoin_iff_mem_unitaryGroup (a b c d : ℤ → ℂ) :
    IsSiteUnitaryCoin a b c d ↔
      ∀ n : ℤ, localCoinMatrix a b c d n ∈ Matrix.unitaryGroup Chirality ℂ := by
  constructor
  · intro h n
    rcases h n with ⟨hn1, horth, hc, hd, hΔ⟩
    set Δ := a n * d n - b n * c n
    have hbc : ‖c n‖ = ‖b n‖ := by
      rw [hc, norm_mul, norm_neg, hΔ, one_mul, norm_star]
    have had : ‖d n‖ = ‖a n‖ := by
      rw [hd, norm_mul, hΔ, one_mul, norm_star]
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    simp only [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.one_apply, sum_chirality]
    cases i <;> cases j <;>
      simp only [localCoinMatrix_LL, localCoinMatrix_LR, localCoinMatrix_RL, localCoinMatrix_RR,
        ↓reduceIte, reduceCtorEq]
    · rw [mul_star_self_eq_norm_sq, mul_star_self_eq_norm_sq, ← hbc]
      exact_mod_cast hn1
    · calc a n * star (c n) + b n * star (d n)
          = a n * star (-Δ * star (b n)) + b n * star (Δ * star (a n)) := by rw [hc, hd]
        _ = 0 := by simp only [star_mul, star_neg, star_star]; ring
    · calc c n * star (a n) + d n * star (b n)
          = (-Δ * star (b n)) * star (a n) + (Δ * star (a n)) * star (b n) := by rw [hc, hd]
        _ = 0 := by ring
    · rw [mul_star_self_eq_norm_sq, mul_star_self_eq_norm_sq, had]
      exact_mod_cast (by linarith [hn1] : ‖c n‖ ^ 2 + ‖a n‖ ^ 2 = 1)
  · intro h n
    have hM := h n
    have hmulR : localCoinMatrix a b c d n * star (localCoinMatrix a b c d n) = 1 :=
      Matrix.mem_unitaryGroup_iff.mp hM
    have hmulL : star (localCoinMatrix a b c d n) * localCoinMatrix a b c d n = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp hM
    have hLL := congrFun (congrFun hmulL Chirality.L) Chirality.L
    have hRR := congrFun (congrFun hmulL Chirality.R) Chirality.R
    have hLR_L := congrFun (congrFun hmulL Chirality.R) Chirality.L
    have hRL_L := congrFun (congrFun hmulR Chirality.R) Chirality.L
    have hLL_R := congrFun (congrFun hmulR Chirality.L) Chirality.L
    simp only [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.one_apply, sum_chirality, localCoinMatrix_LL, localCoinMatrix_LR, localCoinMatrix_RL,
      localCoinMatrix_RR, ↓reduceIte, reduceCtorEq] at hLL hRR hLR_L hRL_L hLL_R
    have hn1 : ‖a n‖ ^ 2 + ‖c n‖ ^ 2 = 1 := by
      have hcast : (((‖a n‖ ^ 2 + ‖c n‖ ^ 2 : ℝ) : ℂ)) = 1 := by
        rw [Complex.ofReal_add, ← star_mul_self_eq_norm_sq, ← star_mul_self_eq_norm_sq]
        exact hLL
      exact_mod_cast hcast
    have horth : a n * star (b n) + c n * star (d n) = 0 := by
      linear_combination hLR_L
    let Δ := a n * d n - b n * c n
    have hc : c n = -Δ * star (b n) := by
      have hcalc : -Δ * star (b n) = c n := by
        calc -Δ * star (b n)
            = d n * (-a n * star (b n)) + c n * (star (b n) * b n) := by simp [Δ]; ring
          _ = d n * (c n * star (d n)) + c n * (star (b n) * b n) := by
              have h1 : -a n * star (b n) = c n * star (d n) := by linear_combination -horth
              rw [h1]
          _ = c n * (star (b n) * b n + star (d n) * d n) := by ring
          _ = c n * 1 := by rw [hRR]
          _ = c n := mul_one _
      exact hcalc.symm
    have hd : d n = Δ * star (a n) := by
      have hcalc : Δ * star (a n) = d n := by
        calc Δ * star (a n)
            = d n * (a n * star (a n)) - b n * (c n * star (a n)) := by simp [Δ]; ring
          _ = d n * (a n * star (a n)) + b n * (d n * star (b n)) := by
              have h2' : c n * star (a n) = -(d n * star (b n)) := by linear_combination hRL_L
              rw [h2']
              ring
          _ = d n * (a n * star (a n) + b n * star (b n)) := by ring
          _ = d n * 1 := by rw [hLL_R]
          _ = d n := mul_one _
      exact hcalc.symm
    have hΔ : ‖Δ‖ = 1 := by
      have hdet : Δ * star Δ = 1 := by
        calc Δ * star Δ
            = (a n * d n - b n * c n) * (star (a n) * star (d n) - star (b n) * star (c n)) := by
                simp only [Δ, star_sub, star_mul]
                ring
          _ = (star (a n) * a n + star (c n) * c n) *
                (star (b n) * b n + star (d n) * d n) -
                (a n * star (b n) + c n * star (d n)) *
                  (star (a n) * b n + star (c n) * d n) := by ring
          _ = 1 * 1 - 0 * (star (a n) * b n + star (c n) * d n) := by rw [hLL, hRR, horth]
          _ = 1 := by ring
      rw [mul_star_self_eq_norm_sq] at hdet
      have hnsq : ‖Δ‖ ^ 2 = 1 := by exact_mod_cast hdet
      nlinarith [norm_nonneg Δ]
    exact ⟨hn1, horth, hc, hd, hΔ⟩

private lemma localUnitary_norm_sq (M : Matrix.unitaryGroup Chirality ℂ) (u v : ℂ) :
    ‖M.1 Chirality.L Chirality.L * u + M.1 Chirality.L Chirality.R * v‖ ^ 2 +
      ‖M.1 Chirality.R Chirality.L * u + M.1 Chirality.R Chirality.R * v‖ ^ 2 =
      ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
  have hM := Matrix.mem_unitaryGroup_iff'.mp M.2
  have hLL := congrFun (congrFun hM Chirality.L) Chirality.L
  have hRR := congrFun (congrFun hM Chirality.R) Chirality.R
  have hLR := congrFun (congrFun hM Chirality.L) Chirality.R
  have hRL := congrFun (congrFun hM Chirality.R) Chirality.L
  simp only [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.one_apply, sum_chirality, ↓reduceIte, reduceCtorEq] at hLL hRR hLR hRL
  set mLL := M.1 Chirality.L Chirality.L
  set mLR := M.1 Chirality.L Chirality.R
  set mRL := M.1 Chirality.R Chirality.L
  set mRR := M.1 Chirality.R Chirality.R
  have hcast :
      (((‖mLL * u + mLR * v‖ ^ 2 + ‖mRL * u + mRR * v‖ ^ 2 : ℝ) : ℂ)) =
        (((‖u‖ ^ 2 + ‖v‖ ^ 2 : ℝ) : ℂ)) := by
    rw [Complex.ofReal_add, Complex.ofReal_add, ← star_mul_self_eq_norm_sq,
      ← star_mul_self_eq_norm_sq, ← star_mul_self_eq_norm_sq, ← star_mul_self_eq_norm_sq]
    calc star (mLL * u + mLR * v) * (mLL * u + mLR * v) +
          star (mRL * u + mRR * v) * (mRL * u + mRR * v)
        = (star mLL * mLL + star mRL * mRL) * (star u * u) +
            (star mLR * mLR + star mRR * mRR) * (star v * v) +
            (star mLL * mLR + star mRL * mRR) * (star u * v) +
            (star mLR * mLL + star mRR * mRL) * (star v * u) := by
            simp only [star_add, star_mul]
            ring
      _ = 1 * (star u * u) + 1 * (star v * v) + 0 * (star u * v) + 0 * (star v * u) := by
            rw [hLL, hRR, hLR, hRL]
      _ = star u * u + star v * v := by ring
  exact_mod_cast hcast

private noncomputable def coinOperatorAux (C : ℤ → Matrix.unitaryGroup Chirality ℂ)
    (ψ : WalkHilbert) : WalkHilbert :=
  ⟨fun p ↦ (C p.1).1 p.2 Chirality.L * ψ (p.1, Chirality.L) +
      (C p.1).1 p.2 Chirality.R * ψ (p.1, Chirality.R), by
    change Memℓp (fun p : ℤ × Chirality ↦
      (C p.1).1 p.2 Chirality.L * ψ (p.1, Chirality.L) +
        (C p.1).1 p.2 Chirality.R * ψ (p.1, Chirality.R)) 2
    rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    refine (summable_prod_of_nonneg (fun _ ↦ sq_nonneg _)).2 ⟨fun _ ↦ Summable.of_finite, ?_⟩
    have hψ := (hasSum_walkHilbert_fiber ψ).summable
    convert hψ using 1
    ext n
    rw [tsum_fintype, sum_chirality, sum_chirality]
    exact localUnitary_norm_sq (C n) (ψ (n, Chirality.L)) (ψ (n, Chirality.R))⟩

/-- Unitary coin operator `C = ∑_n |n⟩⟨n| ⊗ Ĉ_n` on `WalkHilbert`. -/
noncomputable def coinOperator (C : ℤ → Matrix.unitaryGroup Chirality ℂ) :
    WalkHilbert ≃ₗᵢ[ℂ] WalkHilbert where
  toFun := coinOperatorAux C
  map_add' ψ₁ ψ₂ := by
    ext ⟨n, ξ⟩
    simp only [coinOperatorAux, lp.coeFn_add, Pi.add_apply]
    ring
  map_smul' r ψ := by
    ext ⟨n, ξ⟩
    simp only [coinOperatorAux, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring
  invFun := coinOperatorAux (fun n ↦ (C n)⁻¹)
  left_inv ψ := by
    ext ⟨n, ξ⟩
    have hinv : ((C n)⁻¹).1 * (C n).1 = 1 := congrArg Subtype.val (inv_mul_cancel (C n))
    have hL := congrFun (congrFun hinv ξ) Chirality.L
    have hR := congrFun (congrFun hinv ξ) Chirality.R
    simp only [Matrix.mul_apply, Matrix.one_apply, sum_chirality] at hL hR
    change ((C n)⁻¹).1 ξ .L * ((C n).1 .L .L * ψ (n, .L) + (C n).1 .L .R * ψ (n, .R)) +
      ((C n)⁻¹).1 ξ .R * ((C n).1 .R .L * ψ (n, .L) + (C n).1 .R .R * ψ (n, .R)) = ψ (n, ξ)
    calc ((C n)⁻¹).1 ξ .L * ((C n).1 .L .L * ψ (n, .L) + (C n).1 .L .R * ψ (n, .R)) +
          ((C n)⁻¹).1 ξ .R * ((C n).1 .R .L * ψ (n, .L) + (C n).1 .R .R * ψ (n, .R))
        = (((C n)⁻¹).1 ξ .L * (C n).1 .L .L + ((C n)⁻¹).1 ξ .R * (C n).1 .R .L) * ψ (n, .L) +
            (((C n)⁻¹).1 ξ .L * (C n).1 .L .R + ((C n)⁻¹).1 ξ .R * (C n).1 .R .R) * ψ (n, .R) := by
            ring
      _ = (if ξ = .L then 1 else 0) * ψ (n, .L) + (if ξ = .R then 1 else 0) * ψ (n, .R) := by
            rw [hL, hR]
      _ = ψ (n, ξ) := by cases ξ <;> simp
  right_inv ψ := by
    ext ⟨n, ξ⟩
    have hinv : (C n).1 * ((C n)⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel (C n))
    have hL := congrFun (congrFun hinv ξ) Chirality.L
    have hR := congrFun (congrFun hinv ξ) Chirality.R
    simp only [Matrix.mul_apply, Matrix.one_apply, sum_chirality] at hL hR
    change (C n).1 ξ .L * (((C n)⁻¹).1 .L .L * ψ (n, .L) + ((C n)⁻¹).1 .L .R * ψ (n, .R)) +
      (C n).1 ξ .R * (((C n)⁻¹).1 .R .L * ψ (n, .L) + ((C n)⁻¹).1 .R .R * ψ (n, .R)) = ψ (n, ξ)
    calc (C n).1 ξ .L * (((C n)⁻¹).1 .L .L * ψ (n, .L) + ((C n)⁻¹).1 .L .R * ψ (n, .R)) +
          (C n).1 ξ .R * (((C n)⁻¹).1 .R .L * ψ (n, .L) + ((C n)⁻¹).1 .R .R * ψ (n, .R))
        = ((C n).1 ξ .L * ((C n)⁻¹).1 .L .L + (C n).1 ξ .R * ((C n)⁻¹).1 .R .L) * ψ (n, .L) +
            ((C n).1 ξ .L * ((C n)⁻¹).1 .L .R + (C n).1 ξ .R * ((C n)⁻¹).1 .R .R) * ψ (n, .R) := by
            ring
      _ = (if ξ = .L then 1 else 0) * ψ (n, .L) + (if ξ = .R then 1 else 0) * ψ (n, .R) := by
            rw [hL, hR]
      _ = ψ (n, ξ) := by cases ξ <;> simp
  norm_map' ψ := by
    change ‖coinOperatorAux C ψ‖ = ‖ψ‖
    have hsq : ‖coinOperatorAux C ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [← (hasSum_walkHilbert_fiber (coinOperatorAux C ψ)).tsum_eq,
        ← (hasSum_walkHilbert_fiber ψ).tsum_eq]
      congr 1
      ext n
      rw [sum_chirality, sum_chirality]
      exact localUnitary_norm_sq (C n) (ψ (n, Chirality.L)) (ψ (n, Chirality.R))
    nlinarith [norm_nonneg (coinOperatorAux C ψ), norm_nonneg ψ]

@[simp]
lemma coinOperator_apply (C : ℤ → Matrix.unitaryGroup Chirality ℂ) (ψ : WalkHilbert)
    (n : ℤ) (ξ : Chirality) :
    coinOperator C ψ (n, ξ) =
      (C n).1 ξ Chirality.L * ψ (n, Chirality.L) +
        (C n).1 ξ Chirality.R * ψ (n, Chirality.R) := by
  rfl

@[simp]
lemma coinOperator_symm_eq (C : ℤ → Matrix.unitaryGroup Chirality ℂ) :
    (coinOperator C).symm = coinOperator (fun n ↦ (C n)⁻¹) := by
  ext ψ ⟨n, ξ⟩
  rfl

lemma coinOperator_walkKet_L (C : ℤ → Matrix.unitaryGroup Chirality ℂ) (n : ℤ) :
    coinOperator C (walkKet n Chirality.L) =
      (C n).1 Chirality.L Chirality.L • walkKet n Chirality.L +
        (C n).1 Chirality.R Chirality.L • walkKet n Chirality.R := by
  ext ⟨m, ξ⟩
  simp only [coinOperator_apply, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, walkKet_apply]
  cases ξ <;> by_cases hm : m = n <;> simp [hm]

lemma coinOperator_walkKet_R (C : ℤ → Matrix.unitaryGroup Chirality ℂ) (n : ℤ) :
    coinOperator C (walkKet n Chirality.R) =
      (C n).1 Chirality.R Chirality.R • walkKet n Chirality.R +
        (C n).1 Chirality.L Chirality.R • walkKet n Chirality.L := by
  ext ⟨m, ξ⟩
  simp only [coinOperator_apply, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, walkKet_apply]
  cases ξ <;> by_cases hm : m = n <;> simp [hm]

/-- Bijection on `ℤ × Chirality` underlying the shift operator `W`:
`(n, L) ↦ (n + 1, L)` and `(n, R) ↦ (n - 1, R)` on dual coordinates so that
`W |n, L⟩ = |n - 1, L⟩` and `W |n, R⟩ = |n + 1, R⟩`. -/
def shiftIndexEquiv : ℤ × Chirality ≃ ℤ × Chirality where
  toFun p :=
    match p.2 with
    | Chirality.L => (p.1 + 1, Chirality.L)
    | Chirality.R => (p.1 - 1, Chirality.R)
  invFun p :=
    match p.2 with
    | Chirality.L => (p.1 - 1, Chirality.L)
    | Chirality.R => (p.1 + 1, Chirality.R)
  left_inv := fun ⟨n, ξ⟩ ↦ by cases ξ <;> simp
  right_inv := fun ⟨n, ξ⟩ ↦ by cases ξ <;> simp

private noncomputable def reindexWalkHilbert (e : ℤ × Chirality ≃ ℤ × Chirality)
    (ψ : WalkHilbert) : WalkHilbert :=
  ⟨fun p ↦ ψ (e p), by
    change Memℓp (fun p ↦ ψ (e p)) 2
    rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    exact e.summable_iff.mpr (lp_summable_sq ψ)⟩

/-- Unitary conditional shift operator
`W = ∑_n (|n - 1, L⟩⟨n, L| + |n + 1, R⟩⟨n, R|)` on `WalkHilbert`. -/
noncomputable def shiftOperator : WalkHilbert ≃ₗᵢ[ℂ] WalkHilbert where
  toFun := reindexWalkHilbert shiftIndexEquiv
  map_add' _ _ := by ext ⟨n, ξ⟩; rfl
  map_smul' _ _ := by ext ⟨n, ξ⟩; rfl
  invFun := reindexWalkHilbert shiftIndexEquiv.symm
  left_inv ψ := by
    ext p
    change ψ (shiftIndexEquiv (shiftIndexEquiv.symm p)) = ψ p
    rw [shiftIndexEquiv.apply_symm_apply]
  right_inv ψ := by
    ext p
    change ψ (shiftIndexEquiv.symm (shiftIndexEquiv p)) = ψ p
    rw [shiftIndexEquiv.symm_apply_apply]
  norm_map' ψ := by
    change ‖reindexWalkHilbert shiftIndexEquiv ψ‖ = ‖ψ‖
    have hsq : ‖reindexWalkHilbert shiftIndexEquiv ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [lp_norm_sq_eq, lp_norm_sq_eq]
      exact shiftIndexEquiv.tsum_eq (fun p ↦ ‖ψ p‖ ^ 2)
    nlinarith [norm_nonneg (reindexWalkHilbert shiftIndexEquiv ψ), norm_nonneg ψ]

@[simp]
lemma shiftOperator_apply_L (ψ : WalkHilbert) (n : ℤ) :
    shiftOperator ψ (n, Chirality.L) = ψ (n + 1, Chirality.L) := by
  rfl

@[simp]
lemma shiftOperator_apply_R (ψ : WalkHilbert) (n : ℤ) :
    shiftOperator ψ (n, Chirality.R) = ψ (n - 1, Chirality.R) := by
  rfl

@[simp]
lemma shiftOperator_symm_apply_L (ψ : WalkHilbert) (n : ℤ) :
    shiftOperator.symm ψ (n, Chirality.L) = ψ (n - 1, Chirality.L) := by
  rfl

@[simp]
lemma shiftOperator_symm_apply_R (ψ : WalkHilbert) (n : ℤ) :
    shiftOperator.symm ψ (n, Chirality.R) = ψ (n + 1, Chirality.R) := by
  rfl

@[simp]
lemma shiftOperator_walkKet_L (n : ℤ) :
    shiftOperator (walkKet n Chirality.L) = walkKet (n - 1) Chirality.L := by
  ext ⟨m, ξ⟩
  cases ξ
  · simp only [shiftOperator_apply_L, walkKet_apply]
    by_cases hm : m = n - 1
    · subst hm; simp
    · have h : m + 1 ≠ n := by omega
      simp [h, hm]
  · simp [walkKet_apply]

@[simp]
lemma shiftOperator_walkKet_R (n : ℤ) :
    shiftOperator (walkKet n Chirality.R) = walkKet (n + 1) Chirality.R := by
  ext ⟨m, ξ⟩
  cases ξ
  · simp [walkKet_apply]
  · simp only [shiftOperator_apply_R, walkKet_apply]
    by_cases hm : m = n + 1
    · subst hm; simp
    · have h : m - 1 ≠ n := by omega
      simp [h, hm]

/-- One-step quantum walk evolution operator `U = WC` (`shiftOperator ∘ coinOperator C`). -/
noncomputable def evolutionWC (C : ℤ → Matrix.unitaryGroup Chirality ℂ) :
    WalkHilbert ≃ₗᵢ[ℂ] WalkHilbert :=
  (coinOperator C).trans shiftOperator

/-- Conjugated one-step evolution operator `CW` (`coinOperator C ∘ shiftOperator`). -/
noncomputable def evolutionCW (C : ℤ → Matrix.unitaryGroup Chirality ℂ) :
    WalkHilbert ≃ₗᵢ[ℂ] WalkHilbert :=
  shiftOperator.trans (coinOperator C)

lemma evolutionWC_def (C : ℤ → Matrix.unitaryGroup Chirality ℂ) :
    evolutionWC C = (coinOperator C).trans shiftOperator := by rfl

lemma evolutionCW_def (C : ℤ → Matrix.unitaryGroup Chirality ℂ) :
    evolutionCW C = shiftOperator.trans (coinOperator C) := by rfl

@[simp]
lemma evolutionWC_apply (C : ℤ → Matrix.unitaryGroup Chirality ℂ) (ψ : WalkHilbert) :
    evolutionWC C ψ = shiftOperator (coinOperator C ψ) := by rfl

@[simp]
lemma evolutionCW_apply (C : ℤ → Matrix.unitaryGroup Chirality ℂ) (ψ : WalkHilbert) :
    evolutionCW C ψ = coinOperator C (shiftOperator ψ) := by rfl

/-- Explicit one-step `CW` recurrence matching Eq.. -/
lemma evolutionCW_apply_coords (C : ℤ → Matrix.unitaryGroup Chirality ℂ) (ψ : WalkHilbert)
    (n : ℤ) (ξ : Chirality) :
    evolutionCW C ψ (n, ξ) =
      (C n).1 ξ Chirality.L * ψ (n + 1, Chirality.L) +
        (C n).1 ξ Chirality.R * ψ (n - 1, Chirality.R) := by
  simp [evolutionCW_apply]

/-- `WC = W (CW) W⁻¹`: `evolutionWC C` and `evolutionCW C` are unitarily conjugate via `W`. -/
lemma evolutionWC_eq_conj_evolutionCW (C : ℤ → Matrix.unitaryGroup Chirality ℂ)
    (ψ : WalkHilbert) :
    evolutionWC C ψ = shiftOperator (evolutionCW C (shiftOperator.symm ψ)) := by
  simp [evolutionWC_apply, evolutionCW_apply]

/-- Underlying `ℂ`-linear endomorphism of a unitary operator on `WalkHilbert`, used for
`Module.End.HasEigenvalue` and `Module.End.eigenspace`. -/
noncomputable abbrev toEnd (U : WalkHilbert ≃ₗᵢ[ℂ] WalkHilbert) : Module.End ℂ WalkHilbert :=
  U.toLinearEquiv.toLinearMap

/-- `WC` and `CW` have identical eigenvalues on `WalkHilbert` (`[SK, Theorem 3]`, line 129). -/
theorem hasEigenvalue_evolutionWC_iff_evolutionCW
    (C : ℤ → Matrix.unitaryGroup Chirality ℂ) (μ : ℂ) :
    (toEnd (evolutionWC C)).HasEigenvalue μ ↔ (toEnd (evolutionCW C)).HasEigenvalue μ := by
  rw [Module.End.hasEigenvalue_iff, Module.End.hasEigenvalue_iff]
  simp only [Submodule.ne_bot_iff, Module.End.mem_eigenspace_iff]
  constructor
  · rintro ⟨ψ, hψ, hne⟩
    refine ⟨shiftOperator.symm ψ, ?_, ?_⟩
    · apply shiftOperator.injective
      simpa [toEnd, evolutionWC_apply, evolutionCW_apply] using hψ
    · intro h0
      apply hne
      simpa using congrArg shiftOperator h0
  · rintro ⟨φ, hφ, hne⟩
    refine ⟨shiftOperator φ, ?_, ?_⟩
    · simp only [toEnd, LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv] at hφ ⊢
      rw [evolutionWC_eq_conj_evolutionCW, LinearIsometryEquiv.symm_apply_apply, hφ, map_smul]
    · intro h0
      apply hne
      simpa using congrArg shiftOperator.symm h0

/-- Position probability `Pr(n; t) = ∑_{ξ ∈ {L, R}} |⟨n, ξ | U^t | 0, φ⟩|²` at site `n ∈ ℤ`
and step `t ∈ ℕ`. -/
noncomputable def posProb (U : WalkHilbert ≃ₗᵢ[ℂ] WalkHilbert) (φ : CoinHilbert)
    (n : ℤ) (t : ℕ) : ℝ :=
  ‖((U ^ t) (originKet φ)) (n, Chirality.L)‖ ^ 2 +
    ‖((U ^ t) (originKet φ)) (n, Chirality.R)‖ ^ 2

lemma posProb_def (U : WalkHilbert ≃ₗᵢ[ℂ] WalkHilbert) (φ : CoinHilbert) (n : ℤ) (t : ℕ) :
    posProb U φ n t =
      ‖((U ^ t) (originKet φ)) (n, Chirality.L)‖ ^ 2 +
        ‖((U ^ t) (originKet φ)) (n, Chirality.R)‖ ^ 2 := by
  rfl

lemma posProb_eq_sum_inner (U : WalkHilbert ≃ₗᵢ[ℂ] WalkHilbert) (φ : CoinHilbert)
    (n : ℤ) (t : ℕ) :
    posProb U φ n t =
      ∑ ξ : Chirality, ‖inner ℂ (walkKet n ξ) ((U ^ t) (originKet φ))‖ ^ 2 := by
  rw [sum_chirality]
  simp [posProb]

lemma posProb_nonneg (U : WalkHilbert ≃ₗᵢ[ℂ] WalkHilbert) (φ : CoinHilbert) (n : ℤ) (t : ℕ) :
    0 ≤ posProb U φ n t := by
  unfold posProb
  positivity

/-- Conservation of total probability: `∑_{n ∈ ℤ} Pr(n; t) = ‖φ‖²`. -/
theorem hasSum_posProb (U : WalkHilbert ≃ₗᵢ[ℂ] WalkHilbert) (φ : CoinHilbert) (t : ℕ) :
    HasSum (fun n : ℤ ↦ posProb U φ n t) (‖φ‖ ^ 2) := by
  set ψ : WalkHilbert := (U ^ t) (originKet φ)
  have hnorm : ‖ψ‖ = ‖φ‖ := by simp [ψ]
  have hfib := hasSum_walkHilbert_fiber ψ
  rw [hnorm] at hfib
  convert hfib using 1
  ext n
  rw [sum_chirality]
  rfl

theorem summable_posProb (U : WalkHilbert ≃ₗᵢ[ℂ] WalkHilbert) (φ : CoinHilbert) (t : ℕ) :
    Summable (fun n : ℤ ↦ posProb U φ n t) :=
  (hasSum_posProb U φ t).summable

@[simp]
theorem tsum_posProb (U : WalkHilbert ≃ₗᵢ[ℂ] WalkHilbert) (φ : CoinHilbert) (t : ℕ) :
    (∑' n : ℤ, posProb U φ n t) = ‖φ‖ ^ 2 :=
  (hasSum_posProb U φ t).tsum_eq

/-- Discrete probability mass function of the walker's position `X_t ∈ ℤ` at step `t` for a unit
initial coin vector `‖φ‖ = 1`. -/
noncomputable def posPMF (U : WalkHilbert ≃ₗᵢ[ℂ] WalkHilbert) {φ : CoinHilbert}
    (hφ : ‖φ‖ = 1) (t : ℕ) : PMF ℤ :=
  ⟨fun n ↦ ENNReal.ofReal (posProb U φ n t), by
    have h1 := hasSum_posProb U φ t
    rw [hφ, one_pow] at h1
    have hnn := HasSum.toNNReal (fun n ↦ posProb_nonneg U φ n t) h1
    have hcoe := ENNReal.hasSum_coe.mpr hnn
    rw [Real.toNNReal_one, ENNReal.coe_one] at hcoe
    exact hcoe⟩

@[simp]
lemma posPMF_apply (U : WalkHilbert ≃ₗᵢ[ℂ] WalkHilbert) {φ : CoinHilbert}
    (hφ : ‖φ‖ = 1) (t : ℕ) (n : ℤ) :
    posPMF U hφ t n = ENNReal.ofReal (posProb U φ n t) := by
  rfl

/-- Probability distribution of the rescaled position random variable `X_t / t^η` on `ℝ` at step
`t`, represented as a canonical `MeasureTheory.ProbabilityMeasure ℝ`. -/
noncomputable def scaledPosLaw (U : WalkHilbert ≃ₗᵢ[ℂ] WalkHilbert) {φ : CoinHilbert}
    (hφ : ‖φ‖ = 1) (η : ℝ) (t : ℕ) : ProbabilityMeasure ℝ :=
  ⟨((posPMF U hφ t).map (fun n : ℤ ↦ (n : ℝ) / (t : ℝ) ^ η)).toMeasure,
    PMF.toMeasure.isProbabilityMeasure _⟩

/-- Integral of a bounded continuous test function against `scaledPosLaw U hφ η t`. -/
lemma integral_scaledPosLaw (U : WalkHilbert ≃ₗᵢ[ℂ] WalkHilbert) {φ : CoinHilbert}
    (hφ : ‖φ‖ = 1) (η : ℝ) (t : ℕ) (f : ℝ →ᵇ ℝ) :
    ∫ x, f x ∂(scaledPosLaw U hφ η t : Measure ℝ) =
      ∑' n : ℤ, posProb U φ n t * f ((n : ℝ) / (t : ℝ) ^ η) := by
  let g : ℤ → ℝ := fun n ↦ (n : ℝ) / (t : ℝ) ^ η
  have hg : Measurable g := Measurable.of_discrete
  have hcoe : (scaledPosLaw U hφ η t : Measure ℝ) = (posPMF U hφ t).toMeasure.map g := by
    change ((posPMF U hφ t).map g).toMeasure = _
    exact (PMF.toMeasure_map g (posPMF U hφ t) hg).symm
  have hint : Integrable (fun x : ℤ ↦ f (g x)) (posPMF U hφ t).toMeasure :=
    Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable ‖f‖
      (Filter.Eventually.of_forall fun x ↦ f.norm_coe_le_norm (g x))
  rw [hcoe, integral_map hg.aemeasurable f.continuous.aestronglyMeasurable]
  rw [PMF.integral_eq_tsum _ _ hint]
  congr 1
  ext n
  simp [g, posProb_nonneg, smul_eq_mul]

/-- Necessary and sufficient tail-probability criterion for weak convergence `X_t / t^η ⇒ δ_0` in
`MeasureTheory.ProbabilityMeasure ℝ`. -/
theorem tendsto_scaledPosLaw_diracProba_zero_iff
    (U : WalkHilbert ≃ₗᵢ[ℂ] WalkHilbert) {φ : CoinHilbert} (hφ : ‖φ‖ = 1) (η : ℝ) :
    Tendsto (scaledPosLaw U hφ η) atTop (𝓝 (diracProba (0 : ℝ))) ↔
      ∀ ε : ℝ, 0 < ε →
        Tendsto (fun t : ℕ ↦
          ∑' n : ℤ, if ε * (t : ℝ) ^ η ≤ |(n : ℝ)| then posProb U φ n t else 0)
          atTop (𝓝 0) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  constructor
  · intro h ε hε
    let bump : ℝ → ℝ := fun x ↦ min 1 (max 0 (2 * |x| / ε - 1))
    have hcont : Continuous bump := by fun_prop
    have hbnd : ∀ x, |bump x| ≤ 1 := by
      intro x
      have h0 : 0 ≤ bump x := le_min zero_le_one (le_max_left _ _)
      have h1 : bump x ≤ 1 := min_le_left _ _
      rw [abs_of_nonneg h0]
      exact h1
    let f : ℝ →ᵇ ℝ := BoundedContinuousFunction.mkOfBound ⟨bump, hcont⟩ 2 (by
      intro x y
      calc dist (bump x) (bump y) = |bump x - bump y| := Real.dist_eq _ _
        _ ≤ |bump x| + |bump y| := abs_sub _ _
        _ ≤ 1 + 1 := add_le_add (hbnd x) (hbnd y)
        _ = 2 := by ring)
    have hf0 : f 0 = 0 := by
      change min 1 (max 0 (2 * |(0 : ℝ)| / ε - 1)) = 0
      have hle : 2 * |(0 : ℝ)| / ε - 1 ≤ 0 := by simp
      rw [max_eq_left hle, min_eq_right zero_le_one]
    have hlim := h f
    have hdirac : ∫ x, f x ∂(diracProba (0 : ℝ) : Measure ℝ) = 0 := by
      change ∫ x, f x ∂Measure.dirac (0 : ℝ) = 0
      rw [integral_dirac, hf0]
    rw [hdirac] at hlim
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [Filter.eventually_ge_atTop 1] with t ht
    have htpos : 0 < (t : ℝ) ^ η := Real.rpow_pos_of_pos (Nat.cast_pos.mpr ht) η
    have hite_nn : ∀ n : ℤ,
        0 ≤ (if ε * (t : ℝ) ^ η ≤ |(n : ℝ)| then posProb U φ n t else 0) := by
      intro n
      split_ifs
      · exact posProb_nonneg U φ n t
      · exact le_rfl
    have hnonneg :
        0 ≤ ∑' n : ℤ, if ε * (t : ℝ) ^ η ≤ |(n : ℝ)| then posProb U φ n t else 0 :=
      tsum_nonneg hite_nn
    rw [Real.norm_of_nonneg hnonneg, integral_scaledPosLaw]
    refine Summable.tsum_le_tsum (fun n ↦ ?_) ?_ ?_
    · split_ifs with hge
      · have hquot : ε ≤ |(n : ℝ) / (t : ℝ) ^ η| := by
          rw [abs_div, abs_of_pos htpos, le_div_iff₀ htpos]
          exact hge
        have hfb : f ((n : ℝ) / (t : ℝ) ^ η) = 1 := by
          change min 1 (max 0 (2 * |(n : ℝ) / (t : ℝ) ^ η| / ε - 1)) = 1
          have h2 : 1 ≤ 2 * |(n : ℝ) / (t : ℝ) ^ η| / ε - 1 := by
            rw [le_sub_iff_add_le, le_div_iff₀ hε]
            linarith
          rw [max_eq_right (by linarith), min_eq_left h2]
        rw [hfb, mul_one]
      · have hfnn : 0 ≤ f ((n : ℝ) / (t : ℝ) ^ η) :=
          le_min zero_le_one (le_max_left _ _)
        exact mul_nonneg (posProb_nonneg U φ n t) hfnn
    · exact (summable_posProb U φ t).of_nonneg_of_le hite_nn
        (fun n ↦ by split_ifs <;> [exact le_rfl; exact posProb_nonneg U φ n t])
    · exact ((summable_posProb U φ t).mul_right ‖f‖).of_nonneg_of_le
        (fun n ↦ mul_nonneg (posProb_nonneg U φ n t)
          (le_min zero_le_one (le_max_left _ _)))
        (fun n ↦ mul_le_mul_of_nonneg_left (le_trans (le_abs_self _)
          (f.norm_coe_le_norm _)) (posProb_nonneg U φ n t))
  · intro htail f
    have hdirac : ∫ x, f x ∂(diracProba (0 : ℝ) : Measure ℝ) = f 0 := by
      change ∫ x, f x ∂Measure.dirac (0 : ℝ) = f 0
      exact integral_dirac f 0
    rw [hdirac, Metric.tendsto_nhds]
    intro δ hδ
    have hcont0 : ContinuousAt f 0 := f.continuous.continuousAt
    rw [Metric.continuousAt_iff] at hcont0
    obtain ⟨ε, hε, hfε⟩ := hcont0 (δ / 2) (half_pos hδ)
    let M : ℝ := 2 * ‖f‖ + 1
    have hMpos : 0 < M := by positivity
    have htail_ev :=
      (Metric.tendsto_nhds.mp (htail ε hε)) (δ / (2 * M)) (div_pos hδ (by positivity))
    filter_upwards [htail_ev, Filter.eventually_ge_atTop 1] with t ht ht1
    have htpos : 0 < (t : ℝ) ^ η := Real.rpow_pos_of_pos (Nat.cast_pos.mpr ht1) η
    rw [integral_scaledPosLaw, Real.dist_eq]
    have hf0_sum : f 0 = ∑' n : ℤ, posProb U φ n t * f 0 := by
      rw [tsum_mul_right, tsum_posProb, hφ, one_pow, one_mul]
    have hsum1 : Summable (fun n : ℤ ↦ posProb U φ n t * f ((n : ℝ) / (t : ℝ) ^ η)) := by
      refine Summable.of_norm_bounded ((summable_posProb U φ t).mul_right ‖f‖) fun n ↦ ?_
      rw [norm_mul, Real.norm_of_nonneg (posProb_nonneg U φ n t)]
      exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (posProb_nonneg U φ n t)
    have hsum2 : Summable (fun n : ℤ ↦ posProb U φ n t * f 0) :=
      (summable_posProb U φ t).mul_right (f 0)
    rw [hf0_sum, ← hsum1.tsum_sub hsum2]
    have hite_nn : ∀ n : ℤ,
        0 ≤ (if ε * (t : ℝ) ^ η ≤ |(n : ℝ)| then posProb U φ n t else 0) := by
      intro n
      split_ifs
      · exact posProb_nonneg U φ n t
      · exact le_rfl
    have hbound_term : ∀ n : ℤ,
        ‖posProb U φ n t * f ((n : ℝ) / (t : ℝ) ^ η) - posProb U φ n t * f 0‖ ≤
          posProb U φ n t * (δ / 2) +
            M * (if ε * (t : ℝ) ^ η ≤ |(n : ℝ)| then posProb U φ n t else 0) := by
      intro n
      rw [← mul_sub, norm_mul, Real.norm_of_nonneg (posProb_nonneg U φ n t)]
      split_ifs with hge
      · have hdiff : ‖f ((n : ℝ) / (t : ℝ) ^ η) - f 0‖ ≤ M := by
          calc ‖f ((n : ℝ) / (t : ℝ) ^ η) - f 0‖
              ≤ ‖f ((n : ℝ) / (t : ℝ) ^ η)‖ + ‖f 0‖ := norm_sub_le _ _
            _ ≤ ‖f‖ + ‖f‖ := add_le_add (f.norm_coe_le_norm _) (f.norm_coe_le_norm _)
            _ ≤ M := by simp [M]; linarith
        calc posProb U φ n t * ‖f ((n : ℝ) / (t : ℝ) ^ η) - f 0‖
            ≤ posProb U φ n t * M :=
              mul_le_mul_of_nonneg_left hdiff (posProb_nonneg U φ n t)
          _ ≤ posProb U φ n t * (δ / 2) + M * posProb U φ n t := by
              nlinarith [posProb_nonneg U φ n t]
      · push Not at hge
        have hquot : dist ((n : ℝ) / (t : ℝ) ^ η) 0 < ε := by
          rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos htpos, div_lt_iff₀ htpos]
          exact hge
        have hlt := le_of_lt (hfε hquot)
        rw [Real.dist_eq] at hlt
        calc posProb U φ n t * ‖f ((n : ℝ) / (t : ℝ) ^ η) - f 0‖
            ≤ posProb U φ n t * (δ / 2) :=
              mul_le_mul_of_nonneg_left hlt (posProb_nonneg U φ n t)
          _ ≤ posProb U φ n t * (δ / 2) + M * 0 := by linarith
    have hsum_tail :
        Summable (fun n : ℤ ↦ if ε * (t : ℝ) ^ η ≤ |(n : ℝ)| then posProb U φ n t else 0) :=
      (summable_posProb U φ t).of_nonneg_of_le hite_nn
        (fun n ↦ by split_ifs <;> [exact le_rfl; exact posProb_nonneg U φ n t])
    have hsum_rhs : Summable (fun n : ℤ ↦
        posProb U φ n t * (δ / 2) +
          M * (if ε * (t : ℝ) ^ η ≤ |(n : ℝ)| then posProb U φ n t else 0)) :=
      ((summable_posProb U φ t).mul_right (δ / 2)).add (hsum_tail.mul_left M)
    have htsum_le :
        |(∑' n : ℤ, (posProb U φ n t * f ((n : ℝ) / (t : ℝ) ^ η) - posProb U φ n t * f 0))| ≤
          ∑' n : ℤ, (posProb U φ n t * (δ / 2) +
            M * (if ε * (t : ℝ) ^ η ≤ |(n : ℝ)| then posProb U φ n t else 0)) := by
      calc |(∑' n : ℤ, (posProb U φ n t * f ((n : ℝ) / (t : ℝ) ^ η) - posProb U φ n t * f 0))|
          ≤ ∑' n : ℤ, ‖posProb U φ n t * f ((n : ℝ) / (t : ℝ) ^ η) - posProb U φ n t * f 0‖ :=
            norm_tsum_le_tsum_norm (hsum1.sub hsum2).norm
        _ ≤ _ := Summable.tsum_le_tsum hbound_term (hsum1.sub hsum2).norm hsum_rhs
    have hrhs_eq :
        (∑' n : ℤ, (posProb U φ n t * (δ / 2) +
          M * (if ε * (t : ℝ) ^ η ≤ |(n : ℝ)| then posProb U φ n t else 0))) =
          δ / 2 + M * ∑' n : ℤ, if ε * (t : ℝ) ^ η ≤ |(n : ℝ)| then posProb U φ n t else 0 := by
      rw [((summable_posProb U φ t).mul_right (δ / 2)).tsum_add (hsum_tail.mul_left M),
        tsum_mul_right, tsum_posProb, hφ, one_pow, one_mul, tsum_mul_left]
    rw [Real.dist_eq, sub_zero] at ht
    have htnn : 0 ≤ ∑' n : ℤ, if ε * (t : ℝ) ^ η ≤ |(n : ℝ)| then posProb U φ n t else 0 :=
      tsum_nonneg hite_nn
    rw [abs_of_nonneg htnn] at ht
    have hMlt : M * (∑' n : ℤ, if ε * (t : ℝ) ^ η ≤ |(n : ℝ)| then posProb U φ n t else 0) <
        δ / 2 := by
      calc M * (∑' n : ℤ, if ε * (t : ℝ) ^ η ≤ |(n : ℝ)| then posProb U φ n t else 0)
          < M * (δ / (2 * M)) := mul_lt_mul_of_pos_left ht hMpos
        _ = δ / 2 := by field_simp [hMpos.ne']
    linarith [htsum_le, hrhs_eq]

/-- Finite speed of propagation for any local-coin discrete-time quantum walk: starting from
`|0, φ⟩`, all amplitudes outside `[-t, t]` vanish at step `t`. -/
theorem iter_evolutionWC_originKet_eq_zero_of_lt_natAbs
    (C : ℤ → Matrix.unitaryGroup Chirality ℂ) (φ : CoinHilbert) :
    ∀ (t : ℕ) (n : ℤ) (ξ : Chirality),
      t < n.natAbs → ((evolutionWC C ^ t) (originKet φ)) (n, ξ) = 0
  | 0, n, ξ, hn => by
    have hne : n ≠ 0 := by omega
    simp [originKet_apply, hne]
  | t + 1, n, ξ, hn => by
    rw [pow_succ']
    change evolutionWC C ((evolutionWC C ^ t) (originKet φ)) (n, ξ) = 0
    rw [evolutionWC_apply]
    cases ξ with
    | L =>
      rw [shiftOperator_apply_L, coinOperator_apply]
      have hne : t < (n + 1).natAbs := by omega
      rw [iter_evolutionWC_originKet_eq_zero_of_lt_natAbs C φ t (n + 1) .L hne,
        iter_evolutionWC_originKet_eq_zero_of_lt_natAbs C φ t (n + 1) .R hne]
      ring
    | R =>
      rw [shiftOperator_apply_R, coinOperator_apply]
      have hne : t < (n - 1).natAbs := by omega
      rw [iter_evolutionWC_originKet_eq_zero_of_lt_natAbs C φ t (n - 1) .L hne,
        iter_evolutionWC_originKet_eq_zero_of_lt_natAbs C φ t (n - 1) .R hne]
      ring

/-- Position probability `Pr(n; t)` vanishes strictly outside the light cone `|n| ≤ t`. -/
theorem posProb_evolutionWC_eq_zero_of_lt_natAbs
    (C : ℤ → Matrix.unitaryGroup Chirality ℂ) (φ : CoinHilbert) (t : ℕ) (n : ℤ)
    (hn : t < n.natAbs) :
    posProb (evolutionWC C) φ n t = 0 := by
  simp [posProb, iter_evolutionWC_originKet_eq_zero_of_lt_natAbs C φ t n .L hn,
    iter_evolutionWC_originKet_eq_zero_of_lt_natAbs C φ t n .R hn]

/-- Rotation angle `2π α n + 2π θ` at position `n ∈ ℤ` for the inhomogeneous coin `C(α, θ)`. -/
noncomputable def inhomAngle (α θ : ℝ) (n : ℤ) : ℝ :=
  2 * Real.pi * α * (n : ℝ) + 2 * Real.pi * θ

lemma inhomAngle_def (α θ : ℝ) (n : ℤ) :
    inhomAngle α θ n = 2 * Real.pi * α * (n : ℝ) + 2 * Real.pi * θ := by
  rfl

/-- Local `2 × 2` coin matrix `Ĉ_n(α, θ)` of the inhomogeneous quantum walk. -/
noncomputable def inhomLocalMatrix (α θ : ℝ) (n : ℤ) : Matrix Chirality Chirality ℂ :=
  localCoinMatrix
    (fun m ↦ (Real.cos (inhomAngle α θ m) : ℂ))
    (fun m ↦ -(Real.sin (inhomAngle α θ m) : ℂ))
    (fun m ↦ (Real.sin (inhomAngle α θ m) : ℂ))
    (fun m ↦ (Real.cos (inhomAngle α θ m) : ℂ))
    n

/-- The inhomogeneous coin coefficients `(cos Θ_n, -sin Θ_n, sin Θ_n, cos Θ_n)` satisfy all
sitewise unitarity relations of lines 62–63 with determinant `Δ_n = 1`. -/
theorem isSiteUnitaryCoin_inhom (α θ : ℝ) :
    IsSiteUnitaryCoin
      (fun m ↦ (Real.cos (inhomAngle α θ m) : ℂ))
      (fun m ↦ -(Real.sin (inhomAngle α θ m) : ℂ))
      (fun m ↦ (Real.sin (inhomAngle α θ m) : ℂ))
      (fun m ↦ (Real.cos (inhomAngle α θ m) : ℂ)) := by
  intro n
  set c := Real.cos (inhomAngle α θ n)
  set s := Real.sin (inhomAngle α θ n)
  have hcs : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq (inhomAngle α θ n)
  have hcsC : (c : ℂ) * (c : ℂ) - -(s : ℂ) * (s : ℂ) = 1 := by
    exact_mod_cast (by linarith [hcs] : c * c - -s * s = 1)
  have hsc : star (c : ℂ) = (c : ℂ) := Complex.conj_ofReal c
  have hss : star (s : ℂ) = (s : ℂ) := Complex.conj_ofReal s
  change ‖(c : ℂ)‖ ^ 2 + ‖(s : ℂ)‖ ^ 2 = 1 ∧
    (c : ℂ) * star (-(s : ℂ)) + (s : ℂ) * star (c : ℂ) = 0 ∧
    (s : ℂ) = -((c : ℂ) * (c : ℂ) - -(s : ℂ) * (s : ℂ)) * star (-(s : ℂ)) ∧
    (c : ℂ) = ((c : ℂ) * (c : ℂ) - -(s : ℂ) * (s : ℂ)) * star (c : ℂ) ∧
    ‖(c : ℂ) * (c : ℂ) - -(s : ℂ) * (s : ℂ)‖ = 1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    exact hcs
  · rw [star_neg, hss, hsc]
    ring
  · rw [hcsC, star_neg, hss]
    ring
  · rw [hcsC, hsc]
    ring
  · rw [hcsC, norm_one]

/-- Bundled unitary `2 × 2` matrix `Ĉ_n(α, θ) ∈ U(2)` of the inhomogeneous coin. -/
noncomputable def inhomLocalUnitary (α θ : ℝ) (n : ℤ) : Matrix.unitaryGroup Chirality ℂ :=
  ⟨inhomLocalMatrix α θ n, (isSiteUnitaryCoin_iff_mem_unitaryGroup _ _ _ _).mp
    (isSiteUnitaryCoin_inhom α θ) n⟩

@[simp]
lemma inhomLocalUnitary_LL (α θ : ℝ) (n : ℤ) :
    (inhomLocalUnitary α θ n).1 Chirality.L Chirality.L = (Real.cos (inhomAngle α θ n) : ℂ) := by
  rfl

@[simp]
lemma inhomLocalUnitary_LR (α θ : ℝ) (n : ℤ) :
    (inhomLocalUnitary α θ n).1 Chirality.L Chirality.R = -(Real.sin (inhomAngle α θ n) : ℂ) := by
  rfl

@[simp]
lemma inhomLocalUnitary_RL (α θ : ℝ) (n : ℤ) :
    (inhomLocalUnitary α θ n).1 Chirality.R Chirality.L = (Real.sin (inhomAngle α θ n) : ℂ) := by
  rfl

@[simp]
lemma inhomLocalUnitary_RR (α θ : ℝ) (n : ℤ) :
    (inhomLocalUnitary α θ n).1 Chirality.R Chirality.R = (Real.cos (inhomAngle α θ n) : ℂ) := by
  rfl

/-- Inhomogeneous coin operator `C(α, θ)` (`\label{coin}`, lines 74–78). -/
noncomputable def inhomCoin (α θ : ℝ) : WalkHilbert ≃ₗᵢ[ℂ] WalkHilbert :=
  coinOperator (inhomLocalUnitary α θ)

/-- One-step inhomogeneous quantum walk operator `U(α, θ) = W C(α, θ)`. -/
noncomputable def inhomWalkWC (α θ : ℝ) : WalkHilbert ≃ₗᵢ[ℂ] WalkHilbert :=
  evolutionWC (inhomLocalUnitary α θ)

/-- Conjugated one-step inhomogeneous quantum walk operator `C(α, θ) W`. -/
noncomputable def inhomWalkCW (α θ : ℝ) : WalkHilbert ≃ₗᵢ[ℂ] WalkHilbert :=
  evolutionCW (inhomLocalUnitary α θ)

lemma inhomCoin_def (α θ : ℝ) : inhomCoin α θ = coinOperator (inhomLocalUnitary α θ) := by rfl
lemma inhomWalkWC_def (α θ : ℝ) : inhomWalkWC α θ = evolutionWC (inhomLocalUnitary α θ) := by rfl
lemma inhomWalkCW_def (α θ : ℝ) : inhomWalkCW α θ = evolutionCW (inhomLocalUnitary α θ) := by rfl

@[simp]
lemma inhomWalkWC_apply (α θ : ℝ) (ψ : WalkHilbert) :
    inhomWalkWC α θ ψ = shiftOperator (inhomCoin α θ ψ) := by rfl

@[simp]
lemma inhomWalkCW_apply (α θ : ℝ) (ψ : WalkHilbert) :
    inhomWalkCW α θ ψ = inhomCoin α θ (shiftOperator ψ) := by rfl

end Papers.arxiv_1104_2010
