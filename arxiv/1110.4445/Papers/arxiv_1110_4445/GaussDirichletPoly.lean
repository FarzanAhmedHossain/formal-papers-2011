module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kabalan Gaspard, "On the Applications of Cyclotomic Fields in Introductory Number Theory",
arXiv:1110.4445 (v2), https://arxiv.org/abs/1110.4445. Original paper copyright (c) 2011-2012
Kabalan Gaspard, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode,
Sections 5-6). Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original author is implied. See README.md. -/

public import PaperLib.NumberTheory.Cyclotomic.GaussPeriodPoly
public import Mathlib.NumberTheory.Pell

import PaperLib.NumberTheory.Cyclotomic.HalfCyclotomic
import TauCeti.NumberTheory.Cyclotomic.Adjoin
/-!
# Gauss–Dirichlet Polynomials, Cyclotomic Norm Identities, and Pell Solutions ($p \equiv 1 \pmod 4$)
This module formalizes the first part of Section 3 of Kabalan Gaspard, *On the Applications of
Cyclotomic Fields in Introductory Number Theory* (`arXiv:1110.4445v2`, lines 636–876):
Gauss–Dirichlet half-cyclotomic polynomials $q_{\pm 1}(X)$, their canonical integer-polynomial
decomposition $q_{\pm 1}(X) = f(X) \pm \sqrt{p^*} g(X)$, Dirichlet's norm identities, and explicit
cyclotomic solutions to Pell's equation $x^2 - p y^2 = 1$ for primes $p \equiv 1 \pmod 4$.
## Main declarations
- `ZMod.gaussDirichletPolyRes`, `ZMod.gaussDirichletPolyNonres`: $q_1(X) = 2 \Phi_{p, +}(z; X)$ and
  $q_{-1}(X) = 2 \Phi_{p, -}(z; X)$, Legendre-symbol products, and square-index reordering.
- `ZMod.dirichletPolyF`, `ZMod.dirichletPolyG`: canonical $f, g \in \mathbb{Z}[X]$ with
  $q_{\pm 1}(X) = f(X) \pm g_p(\zeta) g(X)$ over any integral domain, unique decomposition for
  $\theta^2 = p^*$, $\mathbb{C}$ specialization, degree/coefficient laws, and $p = 3, 5$ values.
- `ZMod.four_mul_cyclotomic_eq_dirichletPolyF_sq_sub`, `ZMod.dirichletXiOne`, `ZMod.dirichletYOne`,
  `ZMod.prime_mul_dirichletXiOne_sq_sub_pow_mul_dirichletYOne_sq`: $4 \Phi_p = f^2 - p^* g^2$,
  $4p = f(1)^2 - p^* g(1)^2$, and $p \xi_1^2 - (-1)^{(p-1)/2} y_1^2 = 4$.
- `Pell.cyclotomicSolModEightOne`, `Pell.cyclotomicSolModEightFive`: explicit nontrivial solutions
  to $x^2 - p y^2 = 1$ for $p \equiv 1, 5 \pmod 8$, rational formulas, and $(9, -4)$ at $p = 5$.
## Source correspondence
- Lemma 3 (`\label{MainPellLemma}`, lines 664–735): `ZMod.gaussDirichletPolyRes`,
  `ZMod.gaussDirichletPolyNonres`, `ZMod.gaussDirichletPolyRes_eq_two_mul_prod_legendreSym`,
  `ZMod.gaussDirichletPolyNonres_eq_two_mul_prod_legendreSym`, `ZMod.dirichletPolyF`,
  `ZMod.dirichletPolyG`, `ZMod.gaussDirichletPolyRes_eq_map_dirichletPolyF_add`,
  `ZMod.gaussDirichletPolyNonres_eq_map_dirichletPolyF_sub`,
  `ZMod.existsUnique_gaussDirichletPoly_decomp`, `ZMod.gaussDirichletPoly_decomp_eq_dirichletPoly`,
  `ZMod.existsUnique_gaussDirichletPoly_decomp_complex`.
- Norm identity and Equations (`\label{Dirichlet1}`, `\label{Dirichlet2}`, lines 743–776):
  `ZMod.four_mul_cyclotomic_eq_dirichletPolyF_sq_sub`,
  `ZMod.four_mul_prime_eq_eval_one_dirichletPoly_sq_sub`, `ZMod.prime_dvd_eval_one_dirichletPolyF`,
  `ZMod.dirichletXiOne`, `ZMod.dirichletYOne`, `ZMod.mul_dirichletXiOne`,
  `ZMod.prime_mul_dirichletXiOne_sq_sub_pow_mul_dirichletYOne_sq`.
- Square-index reordering (lines 777–782): `ZMod.gaussDirichletPolyRes_eq_two_mul_prod_sq`,
  `ZMod.eval_one_gaussDirichletPolyRes_eq_two_mul_prod_sq`.
- Case 1 ($p \equiv 1, 5 \pmod 8$, lines 789–875): `ZMod.even_dirichletYOne_of_mod_eight_eq_one`,
  `ZMod.even_dirichletXiOne_of_mod_eight_eq_one`,
  `ZMod.half_dirichletYOne_sq_sub_prime_mul_half_dirichletXiOne_sq`,
  `ZMod.four_dvd_eval_one_dirichletPolyG_sq_add_div`,
  `ZMod.two_mul_prime_dvd_eval_one_dirichletPolyF_mul_eval_one_dirichletPolyG`,
  `Pell.cyclotomicSolModEightOne`, `Pell.ratCast_cyclotomicSolModEightOne`, `ZMod.dirichletCubicY`,
  `ZMod.dirichletCubicXi`, `ZMod.eight_dvd_dirichletCubicY`, `ZMod.eight_dvd_dirichletCubicXi`,
  `ZMod.eighth_dirichletCubicY_sq_sub_prime_mul_eighth_dirichletCubicXi_sq`,
  `Pell.cyclotomicSolModEightFive`, `Pell.ratCast_cyclotomicSolModEightFive`,
  `Pell.x_cyclotomicSolModEightFive_five`, `Pell.y_cyclotomicSolModEightFive_five`.
-/
public section
open scoped Polynomial Finset
open Polynomial TauCeti.Multiquadratic ZMod Pell
namespace Papers.arxiv_1110_4445
namespace ZMod
section GaussDirichletPolys
/-- The **residue Gauss–Dirichlet polynomial** $q_1(X) = 2 \Phi_{p, +}(z; X) \in R[X]$. -/
noncomputable def gaussDirichletPolyRes (p : ℕ) [NeZero p] {R : Type*} [CommRing R] (z : R) :
    R[X] := 2 * halfCyclotomicRes p z
/-- The **nonresidue Gauss–Dirichlet polynomial** $q_{-1}(X) = 2 \Phi_{p, -}(z; X) \in R[X]$. -/
noncomputable def gaussDirichletPolyNonres (p : ℕ) [NeZero p] {R : Type*} [CommRing R] (z : R) :
    R[X] := 2 * halfCyclotomicNonres p z
theorem gaussDirichletPolyRes_def (p : ℕ) [NeZero p] {R : Type*} [CommRing R] (z : R) :
    gaussDirichletPolyRes p z = 2 * halfCyclotomicRes p z := by rfl
theorem gaussDirichletPolyNonres_def (p : ℕ) [NeZero p] {R : Type*} [CommRing R] (z : R) :
    gaussDirichletPolyNonres p z = 2 * halfCyclotomicNonres p z := by rfl
@[simp, grind =] theorem map_gaussDirichletPolyRes {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (p : ℕ) [NeZero p] (z : R) :
    (gaussDirichletPolyRes p z).map f = gaussDirichletPolyRes p (f z) := by
  simp [gaussDirichletPolyRes_def]
@[simp, grind =] theorem map_gaussDirichletPolyNonres {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (p : ℕ) [NeZero p] (z : R) :
    (gaussDirichletPolyNonres p z).map f = gaussDirichletPolyNonres p (f z) := by
  simp [gaussDirichletPolyNonres_def]
private lemma natDegree_two_mul_of_monic {R : Type*} [CommRing R] [NeZero (2 : R)] {P : R[X]}
    (hP : P.Monic) : (2 * P).natDegree = P.natDegree := by
  refine natDegree_eq_of_le_of_coeff_ne_zero
    ((natDegree_mul_le (p := (2 : R[X])) (q := P)).trans (by rw [natDegree_ofNat, zero_add])) ?_
  rw [← C_ofNat, coeff_C_mul, hP.coeff_natDegree, mul_one]; exact NeZero.ne (2 : R)
/-- Over any commutative ring with $2 \ne 0$, for odd prime $p \ne 2$,
`ZMod.gaussDirichletPolyRes p z` has `natDegree` $(p - 1)/2$. -/
@[simp, grind =] theorem natDegree_gaussDirichletPolyRes {R : Type*} [CommRing R] [NeZero (2 : R)]
    {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (z : R) :
    (gaussDirichletPolyRes p z).natDegree = (p - 1) / 2 := by
  have : Nontrivial R := ⟨2, 0, NeZero.ne (2 : R)⟩
  rw [gaussDirichletPolyRes_def, natDegree_two_mul_of_monic (monic_halfCyclotomicRes p z),
    natDegree_halfCyclotomicRes hp2]
/-- Over any commutative ring with $2 \ne 0$, for odd prime $p \ne 2$,
`ZMod.gaussDirichletPolyNonres p z` has `natDegree` $(p - 1)/2$. -/
@[simp, grind =] theorem natDegree_gaussDirichletPolyNonres {R : Type*} [CommRing R]
    [NeZero (2 : R)] {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (z : R) :
    (gaussDirichletPolyNonres p z).natDegree = (p - 1) / 2 := by
  have : Nontrivial R := ⟨2, 0, NeZero.ne (2 : R)⟩
  rw [gaussDirichletPolyNonres_def, natDegree_two_mul_of_monic (monic_halfCyclotomicNonres p z),
    natDegree_halfCyclotomicNonres hp2]
@[simp, grind =] theorem eval_gaussDirichletPolyRes (p : ℕ) [NeZero p] {R : Type*} [CommRing R]
    (z x : R) : (gaussDirichletPolyRes p z).eval x = 2 * (halfCyclotomicRes p z).eval x := by
  simp [gaussDirichletPolyRes_def]
@[simp, grind =] theorem eval_gaussDirichletPolyNonres (p : ℕ) [NeZero p] {R : Type*} [CommRing R]
    (z x : R) : (gaussDirichletPolyNonres p z).eval x = 2 * (halfCyclotomicNonres p z).eval x := by
  simp [gaussDirichletPolyNonres_def]
/-- Over an integral domain $R$, $q_1(X) q_{-1}(X) = 4 \Phi_p(X)$ at any primitive $p$-th root. -/
theorem gaussDirichletPolyRes_mul_gaussDirichletPolyNonres {R : Type*} [CommRing R] [IsDomain R]
    {p : ℕ} [Fact p.Prime] {z : R} (hz : IsPrimitiveRoot z p) :
    gaussDirichletPolyRes p z * gaussDirichletPolyNonres p z = 4 * Polynomial.cyclotomic p R := by
  rw [gaussDirichletPolyRes_def, gaussDirichletPolyNonres_def,
    cyclotomic_eq_halfCyclotomicRes_mul_halfCyclotomicNonres hz]; ring
private lemma prod_zmod_eq_prod_filter_legendreSym {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]
    (z : R) (s : Finset (ZMod p)) (e : ℤ) (he : e ≠ 0)
    (hs : ∀ k : ℕ, (k : ZMod p) ∈ s ↔ legendreSym p k = e) :
    ∏ x ∈ s, (X - C (z ^ x.val)) =
      ∏ k ∈ (Finset.Ico 1 p).filter (fun k : ℕ ↦ legendreSym p k = e), (X - C (z ^ k)) :=
  Finset.prod_bij (fun x _ ↦ x.val)
    (fun x hx ↦ by
      have hleg := (hs x.val).mp (by rwa [natCast_zmod_val])
      have h0 : x.val ≠ 0 := fun h ↦ he (by rw [← hleg, h, Nat.cast_zero, legendreSym.at_zero])
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero h0, x.val_lt⟩, hleg⟩)
    (fun _ _ _ _ h ↦ val_injective p h)
    (fun k hk ↦ ⟨(k : ZMod p), (hs k).mpr (Finset.mem_filter.mp hk).2,
      val_natCast_of_lt (Finset.mem_Ico.mp (Finset.mem_filter.mp hk).1).2⟩) (fun _ _ ↦ rfl)
/-- Legendre-symbol product formula for $q_1(X)$ at any prime $p$. -/
theorem gaussDirichletPolyRes_eq_two_mul_prod_legendreSym (p : ℕ) [Fact p.Prime] {R : Type*}
    [CommRing R] (z : R) : gaussDirichletPolyRes p z =
      2 * ∏ k ∈ (Finset.Ico 1 p).filter (fun k : ℕ ↦ legendreSym p k = 1), (X - C (z ^ k)) := by
  rw [gaussDirichletPolyRes_def, halfCyclotomicRes_def, prod_zmod_eq_prod_filter_legendreSym z _ 1
    (by decide) fun k ↦ mem_quadResidues.trans (isQuadResidue_natCast_iff_legendreSym_eq_one k)]
/-- Legendre-symbol product formula for $q_{-1}(X)$ at any prime $p$. -/
theorem gaussDirichletPolyNonres_eq_two_mul_prod_legendreSym (p : ℕ) [Fact p.Prime] {R : Type*}
    [CommRing R] (z : R) : gaussDirichletPolyNonres p z =
      2 * ∏ k ∈ (Finset.Ico 1 p).filter (fun k : ℕ ↦ legendreSym p k = -1), (X - C (z ^ k)) := by
  rw [gaussDirichletPolyNonres_def, halfCyclotomicNonres_def,
    prod_zmod_eq_prod_filter_legendreSym z _ (-1) (by decide) fun k ↦
      mem_quadNonresidues.trans (isQuadNonresidue_natCast_iff_legendreSym_eq_neg_one k)]
/-- **Square-index reordering of $q_1(X)$**: for an odd prime $p \ne 2$ and $z^p = 1$,
$q_1(X) = 2 \prod_{k = 1}^{(p - 1)/2} (X - z^{k^2})$. -/
theorem gaussDirichletPolyRes_eq_two_mul_prod_sq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {R : Type*}
    [CommRing R] {z : R} (hz : z ^ p = 1) :
    gaussDirichletPolyRes p z = 2 * ∏ k ∈ Finset.Icc 1 ((p - 1) / 2), (X - C (z ^ (k ^ 2))) := by
  have hp : p.Prime := Fact.out
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  let S := Finset.Icc 1 ((p - 1) / 2)
  let φ : ℕ → ZMod p := fun k ↦ (k : ZMod p) ^ 2
  have hinj : Set.InjOn φ S := fun k₁ hk₁ k₂ hk₂ heq ↦ by
    rw [Finset.mem_coe, Finset.mem_Icc] at hk₁ hk₂
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp heq with hpos | hneg
    · have hv := congrArg ZMod.val hpos
      rwa [val_natCast_of_lt (by omega), val_natCast_of_lt (by omega)] at hv
    · exfalso
      have hv := congrArg ZMod.val (show ((k₁ + k₂ : ℕ) : ZMod p) = 0 by
        push_cast; linear_combination hneg)
      rw [val_natCast_of_lt (by omega), val_zero] at hv; omega
  have himg : S.image φ = quadResidues p := by
    refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx; rw [Finset.mem_Icc] at hk
      have hk0 : (k : ZMod p) ≠ 0 := fun h0 ↦ by
        have hv := congrArg ZMod.val h0; rw [val_natCast_of_lt (by omega), val_zero] at hv; omega
      exact mem_quadResidues.mpr (isQuadResidue_iff.mpr
        ⟨(isUnit_iff_ne_zero.mpr hk0).pow 2, ⟨(k : ZMod p), sq (k : ZMod p)⟩⟩)
    · rw [Finset.card_image_of_injOn hinj, card_quadResidues_prime hp2]
      dsimp only [S]; rw [Nat.card_Icc]; omega
  rw [gaussDirichletPolyRes_def, halfCyclotomicRes_def, ← himg, Finset.prod_image hinj]
  exact congrArg (2 * ·) (Finset.prod_congr rfl fun k _ ↦ by
    dsimp only [φ]; rw [← Nat.cast_pow, pow_val_natCast_eq_pow hz])
/-- Evaluating the square-index product for $q_1(X)$ at $X = 1$: for odd prime $p \ne 2$ and
$z^p = 1$, $q_1(1) = 2 \prod_{k = 1}^{(p - 1)/2} (1 - z^{k^2})$. -/
theorem eval_one_gaussDirichletPolyRes_eq_two_mul_prod_sq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {R : Type*} [CommRing R] {z : R} (hz : z ^ p = 1) : (gaussDirichletPolyRes p z).eval 1 =
      2 * ∏ k ∈ Finset.Icc 1 ((p - 1) / 2), (1 - z ^ (k ^ 2)) := by
  rw [gaussDirichletPolyRes_eq_two_mul_prod_sq hp2 hz, eval_mul, eval_ofNat, eval_prod]
  exact congrArg (2 * ·) (Finset.prod_congr rfl fun _ _ ↦ by simp)
end GaussDirichletPolys
section DirichletPolysFG
private noncomputable abbrev complexRoot (p : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / p)
private lemma isPrimitiveRoot_complexRoot (p : ℕ) [Fact p.Prime] :
    IsPrimitiveRoot (complexRoot p) p := Complex.isPrimitiveRoot_exp p (Fact.out : p.Prime).ne_zero
private lemma algQuadGaussSum_complexRoot_ne_zero {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    algQuadGaussSum p (complexRoot p) ≠ 0 := fun h0 ↦ by
  have hp : p.Prime := Fact.out
  have hsq := algQuadGaussSum_sq_eq_oddPrimeDiscriminant hp2 (isPrimitiveRoot_complexRoot p)
  rw [h0, zero_pow (by decide), eq_comm, Int.cast_eq_zero] at hsq
  exact (oddPrimeDiscriminant_ne_zero.mpr hp.ne_zero) hsq
/-- Existence of integer polynomials $f, g \in \mathbb{Z}[X]$ expressing the sum and
Gauss-sum-scaled difference of `ZMod.halfCyclotomicRes` and `ZMod.halfCyclotomicNonres` at
$\zeta = e^{2\pi i / p} \in \mathbb{C}$. -/
theorem exists_int_poly_halfCyclotomic_complex {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    let _ : Fact p.Prime := ⟨hp⟩
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / p)
    ∃ f g : ℤ[X], f.map (Int.castRingHom ℂ) = halfCyclotomicRes p ζ + halfCyclotomicNonres p ζ ∧
      C (algQuadGaussSum p ζ) * g.map (Int.castRingHom ℂ) =
        halfCyclotomicRes p ζ - halfCyclotomicNonres p ζ := by
  have : Fact p.Prime := ⟨hp⟩
  let E : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ {complexRoot p}
  let ζ₀ : E := ⟨complexRoot p, IntermediateField.mem_adjoin_simple_self ℚ (complexRoot p)⟩
  have hζ₀ : IsPrimitiveRoot ζ₀ p :=
    IsPrimitiveRoot.of_map_of_injective (isPrimitiveRoot_complexRoot p) E.val.injective
  have : IsCyclotomicExtension {p} ℚ E :=
    (isPrimitiveRoot_complexRoot p).isCyclotomicExtension_adjoin_singleton
  have : FiniteDimensional ℚ E := IsCyclotomicExtension.finiteDimensional {p} ℚ E
  have : IsGalois ℚ E := IsCyclotomicExtension.isGalois {p} ℚ E
  let τ₀ : E := algQuadGaussSum p ζ₀
  have hτ₀_sq : τ₀ ^ 2 = (oddPrimeDiscriminant p : E) :=
    algQuadGaussSum_sq_eq_oddPrimeDiscriminant hp2 hζ₀
  have hτ₀_ne : τ₀ ≠ 0 := fun h0 ↦ (oddPrimeDiscriminant_ne_zero.mpr hp.ne_zero)
    (Int.cast_eq_zero.mp (by rw [h0, zero_pow (by decide)] at hτ₀_sq; exact hτ₀_sq.symm))
  have hrat_of_gal : ∀ x : E, (∀ σ : Gal(E/ℚ), σ x = x) → ∃ q : ℚ, algebraMap ℚ E q = x :=
    fun x hx ↦ IntermediateField.mem_bot.mp <| by
      rw [← IsGalois.fixedField_fixingSubgroup (⊥ : IntermediateField ℚ E),
        IntermediateField.mem_fixedField_iff]; exact fun σ _ ↦ hx σ
  have hσ_action : ∀ σ : Gal(E/ℚ),
      ((halfCyclotomicRes p ζ₀).map σ.toRingHom = halfCyclotomicRes p ζ₀ ∧
        (halfCyclotomicNonres p ζ₀).map σ.toRingHom = halfCyclotomicNonres p ζ₀ ∧ σ τ₀ = τ₀) ∨
      ((halfCyclotomicRes p ζ₀).map σ.toRingHom = halfCyclotomicNonres p ζ₀ ∧
        (halfCyclotomicNonres p ζ₀).map σ.toRingHom = halfCyclotomicRes p ζ₀ ∧ σ τ₀ = -τ₀) := by
    intro σ
    have hpow := IsCyclotomicExtension.autEquivPow_apply_of_pow_eq_one E
      (Polynomial.cyclotomic.irreducible_rat hp.pos) σ hζ₀.pow_eq_one
    rcases isUnit_iff_isQuadResidue_or_isQuadNonresidue.mp (IsCyclotomicExtension.autEquivPow E
        (Polynomial.cyclotomic.irreducible_rat hp.pos) σ).isUnit with huR | huN
    · left; have hc := mem_quadResidues.mpr huR; refine ⟨?_, ?_, ?_⟩
      · simpa [hpow] using halfCyclotomicRes_pow_of_mem_quadResidues hζ₀.pow_eq_one hc
      · simpa [hpow] using halfCyclotomicNonres_pow_of_mem_quadResidues hζ₀.pow_eq_one hc
      · have hm := map_algQuadGaussSum σ.toRingHom p ζ₀
        change σ τ₀ = algQuadGaussSum p (σ ζ₀) at hm
        rw [hm, hpow, algQuadGaussSum_pow hp2 hζ₀, (isQuadResidue_natCast_iff_legendreSym_eq_one
          _).mp (by simpa [natCast_zmod_val] using huR), Int.cast_one, one_mul]
    · right; have hc := mem_quadNonresidues.mpr huN
      refine ⟨?_, ?_, aut_algQuadGaussSum_of_mem_quadNonresidues hζ₀ σ hc⟩
      · simpa [hpow] using halfCyclotomicRes_pow_of_mem_quadNonresidues hζ₀.pow_eq_one hc
      · simpa [hpow] using halfCyclotomicNonres_pow_of_mem_quadNonresidues hζ₀.pow_eq_one hc
  let FK : E[X] := halfCyclotomicRes p ζ₀ + halfCyclotomicNonres p ζ₀
  have hFK_lifts : FK ∈ Polynomial.lifts (Int.castRingHom E) := by
    rw [Polynomial.lifts_iff_coeff_lifts]; intro i
    obtain ⟨q, hq⟩ := hrat_of_gal (FK.coeff i) fun σ ↦ by
      have hmap : FK.map σ.toRingHom = FK := by
        dsimp only [FK]; rw [Polynomial.map_add]
        rcases hσ_action σ with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ <;> [rw [h1, h2]; rw [h1, h2, add_comm]]
      simpa using congrArg (fun P ↦ P.coeff i) hmap
    have hintE : IsIntegral ℤ (algebraMap ℚ E q) := hq ▸ (by
      dsimp only [FK]; rw [coeff_add]; exact (isIntegral_coeff_halfCyclotomicRes hζ₀ i).add
        (isIntegral_coeff_halfCyclotomicNonres hζ₀ i))
    obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp
      ((isIntegral_algebraMap_iff (A := ℚ) (B := E)).mp hintE)
    exact ⟨z, by rw [← hq, ← hz]; simp⟩
  let GK : E[X] := C τ₀⁻¹ * (halfCyclotomicRes p ζ₀ - halfCyclotomicNonres p ζ₀)
  have hGK_lifts : GK ∈ Polynomial.lifts (Int.castRingHom E) := by
    rw [Polynomial.lifts_iff_coeff_lifts]; intro i
    obtain ⟨q, hq⟩ := hrat_of_gal (GK.coeff i) fun σ ↦ by
      have hmap : GK.map σ.toRingHom = GK := by
        dsimp only [GK]; rw [Polynomial.map_mul, map_C, Polynomial.map_sub]
        change C (σ τ₀⁻¹) * ((halfCyclotomicRes p ζ₀).map σ.toRingHom -
          (halfCyclotomicNonres p ζ₀).map σ.toRingHom) = _; rw [map_inv₀]
        rcases hσ_action σ with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
        · rw [h1, h2, h3]
        · rw [h1, h2, h3, inv_neg, C_neg, neg_mul, ← mul_neg, neg_sub]
      simpa using congrArg (fun P ↦ P.coeff i) hmap
    have hmul_eq : algebraMap ℚ E q * τ₀ =
        (halfCyclotomicRes p ζ₀).coeff i - (halfCyclotomicNonres p ζ₀).coeff i := by
      rw [hq]; dsimp only [GK]; rw [coeff_C_mul, coeff_sub]
      linear_combination ((halfCyclotomicRes p ζ₀).coeff i -
        (halfCyclotomicNonres p ζ₀).coeff i) * inv_mul_cancel₀ hτ₀_ne
    have hint_sq : IsIntegral ℤ (algebraMap ℚ E (q ^ 2 * (oddPrimeDiscriminant p : ℚ))) := by
      have heq : algebraMap ℚ E (q ^ 2 * (oddPrimeDiscriminant p : ℚ)) =
          (algebraMap ℚ E q * τ₀) ^ 2 := by
        rw [mul_pow, hτ₀_sq, map_mul, map_pow, _root_.map_intCast]
      rw [heq, hmul_eq]; exact ((isIntegral_coeff_halfCyclotomicRes hζ₀ i).sub
        (isIntegral_coeff_halfCyclotomicNonres hζ₀ i)).pow 2
    obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp
      ((isIntegral_algebraMap_iff (A := ℚ) (B := E)).mp hint_sq)
    have hnum : q * (q.den : ℚ) = (q.num : ℚ) :=
      calc q * (q.den : ℚ) = ((q.num : ℚ) / (q.den : ℚ)) * (q.den : ℚ) := by rw [q.num_div_den]
        _ = (q.num : ℚ) := div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr q.den_nz)
    have hm_int : m * (q.den : ℤ) ^ 2 = q.num ^ 2 * oddPrimeDiscriminant p :=
      Int.cast_injective (α := ℚ) (by
        push_cast
        calc (m : ℚ) * (q.den : ℚ) ^ 2 = (algebraMap ℤ ℚ m) * (q.den : ℚ) ^ 2 := by simp
          _ = (q ^ 2 * (oddPrimeDiscriminant p : ℚ)) * (q.den : ℚ) ^ 2 := by rw [hm]
          _ = (q * (q.den : ℚ)) ^ 2 * (oddPrimeDiscriminant p : ℚ) := by ring
          _ = (q.num : ℚ) ^ 2 * (oddPrimeDiscriminant p : ℚ) := by rw [hnum])
    have hnat : m.natAbs * q.den ^ 2 = q.num.natAbs ^ 2 * p := by
      have h1 := congrArg Int.natAbs hm_int
      rwa [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_pow,
        oddPrimeDiscriminant_natAbs] at h1
    have hdvd_p : q.den * q.den ∣ p :=
      sq q.den ▸ (q.reduced.symm.pow 2 2).dvd_of_dvd_mul_left ⟨m.natAbs, by linarith⟩
    exact ⟨q.num, by
      rw [← hq, ← Rat.intCast_num_of_den_eq_one (Nat.isUnit_iff.mp (hp.squarefree q.den hdvd_p))]
      simp⟩
  obtain ⟨f, hfE⟩ := hFK_lifts; obtain ⟨g, hgE⟩ := hGK_lifts; rw [coe_mapRingHom] at hfE hgE
  have hgE' : C τ₀ * g.map (Int.castRingHom E) =
      halfCyclotomicRes p ζ₀ - halfCyclotomicNonres p ζ₀ := by
    rw [hgE]; dsimp only [GK]; rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hτ₀_ne, C_1, one_mul]
  refine ⟨f, g, ?_, ?_⟩
  · have h := congrArg (Polynomial.map E.val.toRingHom) hfE
    rwa [Polynomial.map_map, RingHom.eq_intCast' (E.val.toRingHom.comp _), Polynomial.map_add,
      map_halfCyclotomicRes, map_halfCyclotomicNonres] at h
  · have h := congrArg (Polynomial.map E.val.toRingHom) hgE'
    rwa [Polynomial.map_mul, map_C, map_algQuadGaussSum, Polynomial.map_map,
      RingHom.eq_intCast' (E.val.toRingHom.comp _), Polynomial.map_sub, map_halfCyclotomicRes,
      map_halfCyclotomicNonres] at h
/-- The canonical polynomial $f(X) \in \mathbb{Z}[X]$ attached to an odd prime $p$ ($0$ else). -/
noncomputable def dirichletPolyF (p : ℕ) : ℤ[X] :=
  let _ := Classical.propDecidable
  if h : p.Prime ∧ p ≠ 2 then (exists_int_poly_halfCyclotomic_complex h.1 h.2).choose else 0
/-- The canonical polynomial $g(X) \in \mathbb{Z}[X]$ attached to an odd prime $p$ (and $0$
otherwise) such that $q_{\pm 1}(X) = f(X) \pm g_p(\zeta) g(X)$. -/
noncomputable def dirichletPolyG (p : ℕ) : ℤ[X] :=
  let _ := Classical.propDecidable
  if h : p.Prime ∧ p ≠ 2 then
    (exists_int_poly_halfCyclotomic_complex h.1 h.2).choose_spec.choose
  else 0
theorem dirichletPolyF_def (p : ℕ) : dirichletPolyF p =
    let _ := Classical.propDecidable
    if h : p.Prime ∧ p ≠ 2 then (exists_int_poly_halfCyclotomic_complex h.1 h.2).choose else 0 :=
  by rfl
theorem dirichletPolyG_def (p : ℕ) : dirichletPolyG p =
    let _ := Classical.propDecidable
    if h : p.Prime ∧ p ≠ 2 then
      (exists_int_poly_halfCyclotomic_complex h.1 h.2).choose_spec.choose
    else 0 := by rfl
private lemma dirichletPoly_spec_of_isRoot {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {R : Type*}
    [CommRing R] {ζ : R} (hroot : IsRoot (Polynomial.cyclotomic p R) ζ) :
    (dirichletPolyF p).map (Int.castRingHom R) =
      halfCyclotomicRes p ζ + halfCyclotomicNonres p ζ ∧
    C (algQuadGaussSum p ζ) * (dirichletPolyG p).map (Int.castRingHom R) =
      halfCyclotomicRes p ζ - halfCyclotomicNonres p ζ := by
  have hp : p.Prime := Fact.out
  have hF : dirichletPolyF p = (exists_int_poly_halfCyclotomic_complex hp hp2).choose := by
    rw [dirichletPolyF_def]; dsimp only; exact dite_eq_left_of_eq_true (eq_true ⟨hp, hp2⟩)
  have hG : dirichletPolyG p =
      (exists_int_poly_halfCyclotomic_complex hp hp2).choose_spec.choose := by
    rw [dirichletPolyG_def]; dsimp only; exact dite_eq_left_of_eq_true (eq_true ⟨hp, hp2⟩)
  obtain ⟨hfC, hgC⟩ := (exists_int_poly_halfCyclotomic_complex hp hp2).choose_spec.choose_spec
  rw [← hF] at hfC; rw [← hG] at hgC
  let Q : ℤ[X] := Polynomial.cyclotomic p ℤ
  have hζC : IsPrimitiveRoot (complexRoot p) p := isPrimitiveRoot_complexRoot p
  have hrootC : eval₂ (Int.castRingHom ℂ) (complexRoot p) Q = 0 := by
    rw [← eval_map, map_cyclotomic]; exact hζC.isRoot_cyclotomic hp.pos
  let φ₀ : AdjoinRoot Q →+* ℂ := AdjoinRoot.lift (Int.castRingHom ℂ) (complexRoot p) hrootC
  have hφ₀_inj : Function.Injective φ₀ := by
    rw [injective_iff_map_eq_zero]; intro x hx
    induction x using AdjoinRoot.induction_on with | ih P =>
    dsimp only [φ₀] at hx; rw [AdjoinRoot.lift_mk] at hx
    have hx' : aeval (complexRoot p) P = 0 := by
      rwa [aeval_def, RingHom.ext_int (algebraMap ℤ ℂ) (Int.castRingHom ℂ)]
    rw [AdjoinRoot.mk_eq_zero, show Q = minpoly ℤ (complexRoot p) from
      Polynomial.cyclotomic_eq_minpoly hζC hp.pos]
    exact minpoly.isIntegrallyClosed_dvd (hζC.isIntegral hp.pos) hx'
  have hfA : (dirichletPolyF p).map (Int.castRingHom (AdjoinRoot Q)) =
      halfCyclotomicRes p (AdjoinRoot.root Q) + halfCyclotomicNonres p (AdjoinRoot.root Q) := by
    apply Polynomial.map_injective φ₀ hφ₀_inj
    rw [Polynomial.map_map, RingHom.eq_intCast' (φ₀.comp _), Polynomial.map_add,
      map_halfCyclotomicRes, map_halfCyclotomicNonres, AdjoinRoot.lift_root hrootC, hfC]
  have hgA : C (algQuadGaussSum p (AdjoinRoot.root Q)) *
        (dirichletPolyG p).map (Int.castRingHom (AdjoinRoot Q)) =
      halfCyclotomicRes p (AdjoinRoot.root Q) - halfCyclotomicNonres p (AdjoinRoot.root Q) := by
    apply Polynomial.map_injective φ₀ hφ₀_inj
    rw [Polynomial.map_mul, map_C, map_algQuadGaussSum, Polynomial.map_map,
      RingHom.eq_intCast' (φ₀.comp _), Polynomial.map_sub, map_halfCyclotomicRes,
      map_halfCyclotomicNonres, AdjoinRoot.lift_root hrootC, hgC]
  have hroot' : eval₂ (Int.castRingHom R) ζ Q = 0 := by rw [← eval_map, map_cyclotomic]; exact hroot
  let φ : AdjoinRoot Q →+* R := AdjoinRoot.lift (Int.castRingHom R) ζ hroot'
  refine ⟨?_, ?_⟩
  · have h := congrArg (Polynomial.map φ) hfA
    rwa [Polynomial.map_map, RingHom.eq_intCast' (φ.comp _), Polynomial.map_add,
      map_halfCyclotomicRes, map_halfCyclotomicNonres, AdjoinRoot.lift_root hroot'] at h
  · have h := congrArg (Polynomial.map φ) hgA
    rwa [Polynomial.map_mul, map_C, map_algQuadGaussSum, Polynomial.map_map,
      RingHom.eq_intCast' (φ.comp _), Polynomial.map_sub, map_halfCyclotomicRes,
      map_halfCyclotomicNonres, AdjoinRoot.lift_root hroot'] at h
/-- Over an integral domain $R$, $f(X) = \Phi_{p, +}(\zeta; X) + \Phi_{p, -}(\zeta; X)$. -/
theorem map_dirichletPolyF_eq_halfCyclotomicRes_add {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {R : Type*} [CommRing R] [IsDomain R] {ζ : R} (hζ : IsPrimitiveRoot ζ p) :
    (dirichletPolyF p).map (Int.castRingHom R) = halfCyclotomicRes p ζ + halfCyclotomicNonres p ζ :=
  (dirichletPoly_spec_of_isRoot hp2 (hζ.isRoot_cyclotomic (Fact.out : p.Prime).pos)).1
/-- Over an integral domain, $g_p(\zeta) g(X) = \Phi_{p, +}(\zeta; X) - \Phi_{p, -}(\zeta; X)$. -/
theorem algQuadGaussSum_mul_map_dirichletPolyG_eq_halfCyclotomicRes_sub {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) {R : Type*} [CommRing R] [IsDomain R] {ζ : R} (hζ : IsPrimitiveRoot ζ p) :
    C (algQuadGaussSum p ζ) * (dirichletPolyG p).map (Int.castRingHom R) =
      halfCyclotomicRes p ζ - halfCyclotomicNonres p ζ :=
  (dirichletPoly_spec_of_isRoot hp2 (hζ.isRoot_cyclotomic (Fact.out : p.Prime).pos)).2
/-- **Gauss–Dirichlet decomposition of $q_1(X)$** over any integral domain $R$. -/
theorem gaussDirichletPolyRes_eq_map_dirichletPolyF_add {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {R : Type*} [CommRing R] [IsDomain R] {ζ : R} (hζ : IsPrimitiveRoot ζ p) :
    gaussDirichletPolyRes p ζ = (dirichletPolyF p).map (Int.castRingHom R) +
      C (algQuadGaussSum p ζ) * (dirichletPolyG p).map (Int.castRingHom R) := by
  rw [gaussDirichletPolyRes_def, map_dirichletPolyF_eq_halfCyclotomicRes_add hp2 hζ,
    algQuadGaussSum_mul_map_dirichletPolyG_eq_halfCyclotomicRes_sub hp2 hζ]; ring
/-- **Gauss–Dirichlet decomposition of $q_{-1}(X)$** over any integral domain $R$. -/
theorem gaussDirichletPolyNonres_eq_map_dirichletPolyF_sub {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {R : Type*} [CommRing R] [IsDomain R] {ζ : R} (hζ : IsPrimitiveRoot ζ p) :
    gaussDirichletPolyNonres p ζ = (dirichletPolyF p).map (Int.castRingHom R) -
      C (algQuadGaussSum p ζ) * (dirichletPolyG p).map (Int.castRingHom R) := by
  rw [gaussDirichletPolyNonres_def, map_dirichletPolyF_eq_halfCyclotomicRes_add hp2 hζ,
    algQuadGaussSum_mul_map_dirichletPolyG_eq_halfCyclotomicRes_sub hp2 hζ]; ring
/-- $\mathbb{Z}[X]$-linear independence of $1$ and $\theta$ in $K[X]$ when $\theta^2 = p^*$. -/
theorem eq_of_map_add_C_mul_map_eq {K : Type*} [Field K] [CharZero K] {p : ℕ} (hp : p.Prime)
    {θ : K} (hθ : θ ^ 2 = (oddPrimeDiscriminant p : K)) {f₁ g₁ f₂ g₂ : ℤ[X]}
    (heq : f₁.map (Int.castRingHom K) + C θ * g₁.map (Int.castRingHom K) =
      f₂.map (Int.castRingHom K) + C θ * g₂.map (Int.castRingHom K)) : f₁ = f₂ ∧ g₁ = g₂ := by
  have hcoeff : ∀ i : ℕ, f₁.coeff i = f₂.coeff i ∧ g₁.coeff i = g₂.coeff i := fun i ↦ by
    have hi := congrArg (fun P : K[X] ↦ P.coeff i) heq
    simp only [coeff_add, coeff_C_mul, coeff_map, eq_intCast] at hi
    by_cases hg : g₁.coeff i = g₂.coeff i
    · rw [hg] at hi; exact ⟨Int.cast_injective (α := K) (by linear_combination hi), hg⟩
    · exfalso
      let a : ℤ := f₂.coeff i - f₁.coeff i; let b : ℤ := g₁.coeff i - g₂.coeff i
      have hb0 : (b : K) ≠ 0 := Int.cast_ne_zero.mpr (sub_ne_zero.mpr hg)
      have hθ_eq : θ = (a : K) / (b : K) := by
        rw [eq_div_iff hb0]; dsimp only [a, b]; push_cast; linear_combination hi
      have hsqQ : ((a : ℚ) / (b : ℚ)) ^ 2 = (oddPrimeDiscriminant p : ℚ) := by
        apply Rat.cast_injective (α := K); push_cast; rw [← hθ_eq, hθ]
      exact not_isSquare_oddPrimeDiscriminant_int hp
        (Rat.isSquare_intCast_iff.mp ⟨(a : ℚ) / (b : ℚ), by linear_combination -hsqQ⟩)
  exact ⟨by ext i; exact (hcoeff i).1, by ext i; exact (hcoeff i).2⟩
/-- Explicit characterization of any $f, g \in \mathbb{Z}[X]$ decomposing
$q_1(X) = f(X) + \theta\,g(X)$ over a characteristic-zero field $K$ with $\theta^2 = p^*$:
$f = \mathrm{dirichletPolyF}(p)$ and $g = \pm \mathrm{dirichletPolyG}(p)$. -/
theorem gaussDirichletPoly_decomp_eq_dirichletPoly {K : Type*} [Field K] [CharZero K] {p : ℕ}
    [Fact p.Prime] (hp2 : p ≠ 2) {ζ : K} (hζ : IsPrimitiveRoot ζ p) {θ : K}
    (hθ : θ ^ 2 = (oddPrimeDiscriminant p : K)) {f g : ℤ[X]}
    (hq1 : gaussDirichletPolyRes p ζ =
      f.map (Int.castRingHom K) + C θ * g.map (Int.castRingHom K)) :
    f = dirichletPolyF p ∧ (g = dirichletPolyG p ∨ g = -dirichletPolyG p) := by
  have hp : p.Prime := Fact.out
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp
      ((algQuadGaussSum_sq_eq_oddPrimeDiscriminant hp2 hζ).trans hθ.symm) with hpos | hneg
  · have hstd := hpos ▸ gaussDirichletPolyRes_eq_map_dirichletPolyF_add hp2 hζ
    obtain ⟨hf, hg⟩ := eq_of_map_add_C_mul_map_eq hp hθ (hq1.symm.trans hstd)
    exact ⟨hf, Or.inl hg⟩
  · have hstd := gaussDirichletPolyRes_eq_map_dirichletPolyF_add hp2 hζ
    rw [hneg, C_neg, neg_mul, ← mul_neg, ← Polynomial.map_neg] at hstd
    obtain ⟨hf, hg⟩ := eq_of_map_add_C_mul_map_eq hp hθ (hq1.symm.trans hstd)
    exact ⟨hf, Or.inr hg⟩
/-- **Unique Gauss–Dirichlet quadratic decomposition**: in any characteristic-zero field $K$, for
odd prime $p \ne 2$, primitive $p$-th root $\zeta \in K$, and $\theta^2 = p^*$, there exist unique
$f, g \in \mathbb{Z}[X]$ with $q_{\pm 1}(X) = f(X) \pm \theta\,g(X)$. -/
theorem existsUnique_gaussDirichletPoly_decomp {K : Type*} [Field K] [CharZero K] {p : ℕ}
    [Fact p.Prime] (hp2 : p ≠ 2) {ζ : K} (hζ : IsPrimitiveRoot ζ p) {θ : K}
    (hθ : θ ^ 2 = (oddPrimeDiscriminant p : K)) : ∃! fg : ℤ[X] × ℤ[X],
      gaussDirichletPolyRes p ζ =
        fg.1.map (Int.castRingHom K) + C θ * fg.2.map (Int.castRingHom K) ∧
      gaussDirichletPolyNonres p ζ =
        fg.1.map (Int.castRingHom K) - C θ * fg.2.map (Int.castRingHom K) := by
  have hp : p.Prime := Fact.out
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp
      ((algQuadGaussSum_sq_eq_oddPrimeDiscriminant hp2 hζ).trans hθ.symm) with hpos | hneg
  · have h1 := hpos ▸ gaussDirichletPolyRes_eq_map_dirichletPolyF_add hp2 hζ
    exact ⟨(dirichletPolyF p, dirichletPolyG p),
      ⟨h1, hpos ▸ gaussDirichletPolyNonres_eq_map_dirichletPolyF_sub hp2 hζ⟩, fun ⟨_, _⟩ ⟨hq1, _⟩ ↦
      Prod.ext_iff.mpr (eq_of_map_add_C_mul_map_eq hp hθ (hq1.symm.trans h1))⟩
  · have h1 : gaussDirichletPolyRes p ζ = (dirichletPolyF p).map (Int.castRingHom K) +
        C θ * (-dirichletPolyG p).map (Int.castRingHom K) := by
      rw [Polynomial.map_neg, mul_neg, ← neg_mul, ← C_neg, ← hneg]
      exact gaussDirichletPolyRes_eq_map_dirichletPolyF_add hp2 hζ
    have h2 : gaussDirichletPolyNonres p ζ = (dirichletPolyF p).map (Int.castRingHom K) -
        C θ * (-dirichletPolyG p).map (Int.castRingHom K) := by
      rw [gaussDirichletPolyNonres_eq_map_dirichletPolyF_sub hp2 hζ, hneg, Polynomial.map_neg,
        C_neg, neg_mul, mul_neg]
    exact ⟨(dirichletPolyF p, -dirichletPolyG p), ⟨h1, h2⟩, fun ⟨_, _⟩ ⟨hq1, _⟩ ↦
      Prod.ext_iff.mpr (eq_of_map_add_C_mul_map_eq hp hθ (hq1.symm.trans h1))⟩
/-- Specialization of the unique Gauss–Dirichlet decomposition to $\mathbb{C}$. -/
theorem existsUnique_gaussDirichletPoly_decomp_complex {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / p)
    let θ : ℂ := if p % 4 = 1 then ((Real.sqrt p : ℝ) : ℂ) else Complex.I * ((Real.sqrt p : ℝ) : ℂ)
    ∃! fg : ℤ[X] × ℤ[X],
      gaussDirichletPolyRes p ζ =
        fg.1.map (Int.castRingHom ℂ) + C θ * fg.2.map (Int.castRingHom ℂ) ∧
      gaussDirichletPolyNonres p ζ =
        fg.1.map (Int.castRingHom ℂ) - C θ * fg.2.map (Int.castRingHom ℂ) := by
  have hθ : (if p % 4 = 1 then ((Real.sqrt p : ℝ) : ℂ)
      else Complex.I * ((Real.sqrt p : ℝ) : ℂ)) ^ 2 = (oddPrimeDiscriminant p : ℂ) := by
    split_ifs with hp4
    · rw [oddPrimeDiscriminant_of_mod_four_eq_one hp4, ← Complex.ofReal_pow,
        Real.sq_sqrt (Nat.cast_nonneg p), Complex.ofReal_natCast, Int.cast_natCast]
    · rw [oddPrimeDiscriminant_of_mod_four_ne_one hp4, mul_pow, Complex.I_sq, ← Complex.ofReal_pow,
        Real.sq_sqrt (Nat.cast_nonneg p), Complex.ofReal_natCast, Int.cast_neg, Int.cast_natCast,
        neg_one_mul]
  exact existsUnique_gaussDirichletPoly_decomp hp2 (isPrimitiveRoot_complexRoot p) hθ
/-- Counterexample witness at $p = 3$ in $\mathbb{C}$ ($\zeta = e^{2\pi i / 3}$) showing that
$\zeta^{(p^2 - 1)/8} \prod_{k = 1}^{(p - 1)/2} (1 - \zeta^k)^2$ does not square to $p^* = -3$. -/
theorem pow_mul_prod_one_sub_sq_three_sq_ne_oddPrimeDiscriminant :
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
    (ζ ^ ((3 ^ 2 - 1) / 8) * ∏ k ∈ Finset.Icc 1 ((3 - 1) / 2), (1 - ζ ^ k) ^ 2) ^ 2 ≠
      (oddPrimeDiscriminant 3 : ℂ) := by
  intro ζ heq
  have hζ : IsPrimitiveRoot ζ 3 := Complex.isPrimitiveRoot_exp 3 (by decide)
  have hroot : ζ ^ 2 + ζ + 1 = 0 := by
    have hr := hζ.isRoot_cyclotomic (by decide : 0 < 3)
    rwa [IsRoot.def, Polynomial.cyclotomic_three, eval_add, eval_add, eval_pow, eval_X,
      eval_one] at hr
  rw [show (3 ^ 2 - 1) / 8 = 1 by decide, show Finset.Icc 1 ((3 - 1) / 2) = {1} by decide,
    Finset.prod_singleton, pow_one, oddPrimeDiscriminant_of_mod_four_eq_three (by decide)] at heq
  push_cast at heq
  have hval : (ζ * (1 - ζ) ^ 2) ^ 2 = 9 * ζ :=
    calc (ζ * (1 - ζ) ^ 2) ^ 2 = (ζ * (-3 * ζ)) ^ 2 := by congr 2; linear_combination hroot
      _ = 9 * ζ ^ 3 * ζ := by ring
      _ = 9 * ζ := by rw [hζ.pow_eq_one, mul_one]
  rw [hval] at heq
  exact (by norm_num : (21 : ℂ) ≠ 0) (by linear_combination 27 * hroot - (3 * ζ + 2) * heq)
private lemma coeff_half_halfCyclotomic_complexRoot {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (halfCyclotomicRes p (complexRoot p)).coeff ((p - 1) / 2) = 1 ∧
      (halfCyclotomicNonres p (complexRoot p)).coeff ((p - 1) / 2) = 1 :=
  ⟨by rw [← natDegree_halfCyclotomicRes hp2 (complexRoot p)]
      exact (monic_halfCyclotomicRes p _).leadingCoeff,
   by rw [← natDegree_halfCyclotomicNonres hp2 (complexRoot p)]
      exact (monic_halfCyclotomicNonres p _).leadingCoeff⟩
/-- For an odd prime $p \ne 2$, `(dirichletPolyF p).coeff ((p - 1) / 2) = 2`. -/
theorem coeff_dirichletPolyF_half {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (dirichletPolyF p).coeff ((p - 1) / 2) = 2 := by
  have hm := congrArg (fun P : ℂ[X] ↦ P.coeff ((p - 1) / 2))
    (map_dirichletPolyF_eq_halfCyclotomicRes_add hp2 (isPrimitiveRoot_complexRoot p))
  obtain ⟨h1, h2⟩ := coeff_half_halfCyclotomic_complexRoot hp2
  rw [coeff_map, eq_intCast, coeff_add, h1, h2] at hm
  exact_mod_cast hm.trans (by norm_num : (1 : ℂ) + 1 = 2)
/-- For an odd prime $p \ne 2$ and $k > (p - 1)/2$, `(dirichletPolyF p).coeff k = 0`. -/
theorem coeff_dirichletPolyF_eq_zero_of_gt {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {k : ℕ}
    (hk : (p - 1) / 2 < k) : (dirichletPolyF p).coeff k = 0 := by
  have hm := congrArg (fun P : ℂ[X] ↦ P.coeff k)
    (map_dirichletPolyF_eq_halfCyclotomicRes_add hp2 (isPrimitiveRoot_complexRoot p))
  rw [coeff_map, eq_intCast, coeff_add,
    coeff_eq_zero_of_natDegree_lt ((natDegree_halfCyclotomicRes hp2 _).trans_lt hk),
    coeff_eq_zero_of_natDegree_lt ((natDegree_halfCyclotomicNonres hp2 _).trans_lt hk),
    add_zero, Int.cast_eq_zero] at hm; exact hm
/-- For an odd prime $p \ne 2$, `(dirichletPolyF p).natDegree = (p - 1) / 2`. -/
@[simp, grind =] theorem natDegree_dirichletPolyF {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (dirichletPolyF p).natDegree = (p - 1) / 2 :=
  natDegree_eq_of_le_of_coeff_ne_zero
    (natDegree_le_iff_coeff_eq_zero.mpr fun _ hk ↦ coeff_dirichletPolyF_eq_zero_of_gt hp2 hk)
    (by rw [coeff_dirichletPolyF_half hp2]; decide)
/-- For an odd prime $p \ne 2$, `ZMod.dirichletPolyF p` has leading coefficient $2$. -/
theorem leadingCoeff_dirichletPolyF {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (dirichletPolyF p).leadingCoeff = 2 := by
  rw [leadingCoeff, natDegree_dirichletPolyF hp2, coeff_dirichletPolyF_half hp2]
/-- For an odd prime $p \ne 2$ and $k \ge (p - 1)/2$, `(dirichletPolyG p).coeff k = 0`. -/
theorem coeff_dirichletPolyG_eq_zero_of_ge {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {k : ℕ}
    (hk : (p - 1) / 2 ≤ k) : (dirichletPolyG p).coeff k = 0 := by
  have hm := congrArg (fun P : ℂ[X] ↦ P.coeff k)
    (algQuadGaussSum_mul_map_dirichletPolyG_eq_halfCyclotomicRes_sub hp2
      (isPrimitiveRoot_complexRoot p))
  rw [coeff_C_mul, coeff_map, eq_intCast, coeff_sub] at hm
  have hrhs : (halfCyclotomicRes p (complexRoot p)).coeff k -
      (halfCyclotomicNonres p (complexRoot p)).coeff k = 0 := by
    rcases eq_or_lt_of_le hk with rfl | hlt
    · obtain ⟨h1, h2⟩ := coeff_half_halfCyclotomic_complexRoot hp2; rw [h1, h2, sub_self]
    · rw [coeff_eq_zero_of_natDegree_lt ((natDegree_halfCyclotomicRes hp2 _).trans_lt hlt),
        coeff_eq_zero_of_natDegree_lt ((natDegree_halfCyclotomicNonres hp2 _).trans_lt hlt),
        sub_self]
  rw [hrhs, mul_eq_zero, or_iff_right (algQuadGaussSum_complexRoot_ne_zero hp2),
    Int.cast_eq_zero] at hm; exact hm
/-- For an odd prime $p \ne 2$, `(dirichletPolyF p).coeff ((p - 1) / 2 - 1) = 1`. -/
theorem coeff_dirichletPolyF_sub_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (dirichletPolyF p).coeff ((p - 1) / 2 - 1) = 1 := by
  have hζ := isPrimitiveRoot_complexRoot p
  have hm := congrArg (fun P : ℂ[X] ↦ P.coeff ((p - 1) / 2 - 1))
    (map_dirichletPolyF_eq_halfCyclotomicRes_add hp2 hζ)
  rw [coeff_map, eq_intCast, coeff_add, coeff_sub_one_halfCyclotomicRes hp2,
    coeff_sub_one_halfCyclotomicNonres hp2, ← neg_add, quadPeriodRes_add_quadPeriodNonres hζ,
    neg_neg, ← Int.cast_one, Int.cast_inj] at hm; exact hm
/-- For an odd prime $p \ne 2$, `(dirichletPolyG p).coeff ((p - 1) / 2 - 1) = -1`. -/
theorem coeff_dirichletPolyG_sub_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (dirichletPolyG p).coeff ((p - 1) / 2 - 1) = -1 := by
  have hm := congrArg (fun P : ℂ[X] ↦ P.coeff ((p - 1) / 2 - 1))
    (algQuadGaussSum_mul_map_dirichletPolyG_eq_halfCyclotomicRes_sub hp2
      (isPrimitiveRoot_complexRoot p))
  rw [coeff_C_mul, coeff_map, eq_intCast, coeff_sub, coeff_sub_one_halfCyclotomicRes hp2,
    coeff_sub_one_halfCyclotomicNonres hp2] at hm
  have hm' : algQuadGaussSum p (complexRoot p) *
      (((dirichletPolyG p).coeff ((p - 1) / 2 - 1) : ℂ) - (-1 : ℂ)) = 0 := by
    linear_combination hm + algQuadGaussSum_eq_sub (p := p) (complexRoot p)
  have hdiff := (mul_eq_zero.mp hm').resolve_left (algQuadGaussSum_complexRoot_ne_zero hp2)
  exact Int.cast_injective (α := ℂ) (by simpa using sub_eq_zero.mp hdiff)
/-- For an odd prime $p \ne 2$, `(dirichletPolyG p).natDegree = (p - 1) / 2 - 1`. -/
@[simp, grind =] theorem natDegree_dirichletPolyG {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (dirichletPolyG p).natDegree = (p - 1) / 2 - 1 := by
  have hpos : 1 ≤ (p - 1) / 2 := by have := (Fact.out : p.Prime).two_le; omega
  refine natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_iff_coeff_eq_zero.mpr fun _ hk ↦
    coeff_dirichletPolyG_eq_zero_of_ge hp2 (by omega)) ?_
  rw [coeff_dirichletPolyG_sub_one hp2]; decide
/-- For an odd prime $p \ne 2$, `ZMod.dirichletPolyG p` is nonzero. -/
theorem dirichletPolyG_ne_zero {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) : dirichletPolyG p ≠ 0 :=
  fun h0 ↦ (by decide : (0 : ℤ) ≠ -1) (by simpa [h0] using coeff_dirichletPolyG_sub_one hp2)
/-- For any prime $p > 3$, `(dirichletPolyF p).coeff 0 = 2 * (-1) ^ ((p - 1) / 2)`. -/
theorem coeff_zero_dirichletPolyF {p : ℕ} [Fact p.Prime] (hp3 : 3 < p) :
    (dirichletPolyF p).coeff 0 = 2 * (-1 : ℤ) ^ ((p - 1) / 2) := by
  have hp2 : p ≠ 2 := by omega
  have hζ := isPrimitiveRoot_complexRoot p
  have hm := congrArg (fun P : ℂ[X] ↦ P.eval 0) (map_dirichletPolyF_eq_halfCyclotomicRes_add hp2 hζ)
  rw [eval_map, eval₂_at_zero, eq_intCast, eval_add, eval_zero_halfCyclotomicRes hp3 hζ.pow_eq_one,
    eval_zero_halfCyclotomicNonres hp3 hζ.pow_eq_one, legendreSym_neg_one_eq_pow hp2,
    ← Int.cast_add, ← two_mul] at hm; exact Int.cast_injective hm
/-- For any prime $p > 3$, `(dirichletPolyG p).coeff 0 = 0`. -/
theorem coeff_zero_dirichletPolyG {p : ℕ} [Fact p.Prime] (hp3 : 3 < p) :
    (dirichletPolyG p).coeff 0 = 0 := by
  have hp2 : p ≠ 2 := by omega
  have hζ := isPrimitiveRoot_complexRoot p
  have hm := congrArg (fun P : ℂ[X] ↦ P.eval 0)
    (algQuadGaussSum_mul_map_dirichletPolyG_eq_halfCyclotomicRes_sub hp2 hζ)
  rw [eval_mul, eval_C, eval_map, eval₂_at_zero, eq_intCast, eval_sub,
    eval_zero_halfCyclotomicRes hp3 hζ.pow_eq_one,
    eval_zero_halfCyclotomicNonres hp3 hζ.pow_eq_one, sub_self, mul_eq_zero,
    or_iff_right (algQuadGaussSum_complexRoot_ne_zero hp2), Int.cast_eq_zero] at hm; exact hm
/-- Explicit evaluation at $p = 3$: `dirichletPolyF 3 = 2 * X + 1`. -/
@[simp, grind =] theorem dirichletPolyF_three : dirichletPolyF 3 = 2 * X + 1 := by
  ext (_ | _ | i)
  · simpa using coeff_dirichletPolyF_sub_one (p := 3) (by decide)
  · simpa [coeff_one] using coeff_dirichletPolyF_half (p := 3) (by decide)
  · rw [coeff_dirichletPolyF_eq_zero_of_gt (p := 3) (by decide) (by omega)]
    simp [coeff_X, coeff_one]
/-- Explicit evaluation at $p = 3$: `dirichletPolyG 3 = -1`. -/
@[simp, grind =] theorem dirichletPolyG_three : dirichletPolyG 3 = -1 := by
  ext (_ | i)
  · simpa using coeff_dirichletPolyG_sub_one (p := 3) (by decide)
  · rw [coeff_dirichletPolyG_eq_zero_of_ge (p := 3) (by decide) (by omega)]; simp [coeff_one]
/-- Explicit evaluation at $p = 5$: `dirichletPolyF 5 = 2 * X ^ 2 + X + 2`. -/
@[simp, grind =] theorem dirichletPolyF_five : dirichletPolyF 5 = 2 * X ^ 2 + X + 2 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  ext (_ | _ | _ | i)
  · have h := coeff_zero_dirichletPolyF (p := 5) (by decide); norm_num at h
    simp [h]
  · have h := coeff_dirichletPolyF_sub_one (p := 5) (by decide); norm_num at h
    simp [h]
  · have h := coeff_dirichletPolyF_half (p := 5) (by decide); norm_num at h
    simp [h, coeff_X]
  · rw [coeff_dirichletPolyF_eq_zero_of_gt (p := 5) (by decide) (by omega)]
    simp [coeff_X_pow, coeff_X]
/-- Explicit evaluation at $p = 5$: `dirichletPolyG 5 = -X`. -/
@[simp, grind =] theorem dirichletPolyG_five : dirichletPolyG 5 = -X := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  ext (_ | _ | i)
  · simp [coeff_zero_dirichletPolyG (p := 5) (by decide)]
  · have h := coeff_dirichletPolyG_sub_one (p := 5) (by decide); norm_num at h; simp [h]
  · rw [coeff_dirichletPolyG_eq_zero_of_ge (p := 5) (by decide) (by omega)]; simp [coeff_X]
end DirichletPolysFG
section DirichletNormEquations
/-- **Cyclotomic polynomial norm identity in $\mathbb{Z}[X]$**: $4 \Phi_p = f^2 - p^* g^2$. -/
theorem four_mul_cyclotomic_eq_dirichletPolyF_sq_sub {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    4 * Polynomial.cyclotomic p ℤ =
      dirichletPolyF p ^ 2 - C (oddPrimeDiscriminant p) * dirichletPolyG p ^ 2 := by
  have hζ := isPrimitiveRoot_complexRoot p
  apply Polynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective
  rw [Polynomial.map_mul, Polynomial.map_ofNat, map_cyclotomic,
    ← gaussDirichletPolyRes_mul_gaussDirichletPolyNonres hζ,
    gaussDirichletPolyRes_eq_map_dirichletPolyF_add hp2 hζ,
    gaussDirichletPolyNonres_eq_map_dirichletPolyF_sub hp2 hζ,
    Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul, map_C, eq_intCast,
    ← algQuadGaussSum_sq_eq_oddPrimeDiscriminant hp2 hζ, Polynomial.map_pow, C_pow]; ring
/-- **Dirichlet's first evaluated norm equation**: $4p = f(1)^2 - p^* g(1)^2$. -/
theorem four_mul_prime_eq_eval_one_dirichletPoly_sq_sub {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    4 * (p : ℤ) =
      (dirichletPolyF p).eval 1 ^ 2 - oddPrimeDiscriminant p * (dirichletPolyG p).eval 1 ^ 2 := by
  have hev := congrArg (Polynomial.eval 1) (four_mul_cyclotomic_eq_dirichletPolyF_sq_sub hp2)
  rwa [eval_mul, eval_ofNat, eval_one_cyclotomic_prime, eval_sub, eval_pow, eval_mul, eval_C,
    eval_pow] at hev
/-- For any odd prime $p \ne 2$, $p$ divides $f(1)$ in $\mathbb{Z}$. -/
theorem prime_dvd_eval_one_dirichletPolyF {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (p : ℤ) ∣ (dirichletPolyF p).eval 1 := by
  have hsq : (dirichletPolyF p).eval 1 ^ 2 =
      4 * (p : ℤ) + oddPrimeDiscriminant p * (dirichletPolyG p).eval 1 ^ 2 := by
    linarith [four_mul_prime_eq_eval_one_dirichletPoly_sq_sub hp2]
  exact (Nat.prime_iff_prime_int.mp Fact.out).dvd_of_dvd_pow (hsq ▸ dvd_add (dvd_mul_left (p : ℤ) 4)
    (dvd_mul_of_dvd_left (dvd_oddPrimeDiscriminant_iff.mpr dvd_rfl) _))
/-- Dirichlet's reduced first coordinate $\xi_1 = f(1) / p \in \mathbb{Z}$. -/
noncomputable def dirichletXiOne (p : ℕ) : ℤ := (dirichletPolyF p).eval 1 / (p : ℤ)
/-- Dirichlet's second coordinate $y_1 = g(1) \in \mathbb{Z}$. -/
noncomputable def dirichletYOne (p : ℕ) : ℤ := (dirichletPolyG p).eval 1
theorem dirichletXiOne_def (p : ℕ) :
    dirichletXiOne p = (dirichletPolyF p).eval 1 / (p : ℤ) := by rfl
theorem dirichletYOne_def (p : ℕ) : dirichletYOne p = (dirichletPolyG p).eval 1 := by rfl
/-- Exact divisibility identity $p \cdot \xi_1 = f(1)$ for an odd prime $p \ne 2$. -/
@[simp, grind =] theorem mul_dirichletXiOne {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (p : ℤ) * dirichletXiOne p = (dirichletPolyF p).eval 1 :=
  Int.mul_ediv_cancel' (prime_dvd_eval_one_dirichletPolyF hp2)
/-- **Dirichlet's second norm equation**: $p \xi_1^2 - (-1)^{(p - 1)/2} y_1^2 = 4$. -/
theorem prime_mul_dirichletXiOne_sq_sub_pow_mul_dirichletYOne_sq {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) :
    (p : ℤ) * dirichletXiOne p ^ 2 - (-1 : ℤ) ^ ((p - 1) / 2) * dirichletYOne p ^ 2 = 4 := by
  have hp : p.Prime := Fact.out
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero : (p : ℤ) ≠ 0)
  have hd1 := four_mul_prime_eq_eval_one_dirichletPoly_sq_sub hp2
  rw [oddPrimeDiscriminant_eq_neg_one_pow_pred_div_two_mul (hp.odd_of_ne_two hp2),
    ← mul_dirichletXiOne hp2, ← dirichletYOne_def] at hd1; linear_combination -hd1
/-- Specialization of Dirichlet's second norm equation to $p \equiv 1 \pmod 4$:
$y_1^2 - p \xi_1^2 = -4$. -/
theorem dirichletYOne_sq_sub_prime_mul_dirichletXiOne_sq_of_mod_four_eq_one {p : ℕ} [Fact p.Prime]
    (hp4 : p % 4 = 1) : dirichletYOne p ^ 2 - (p : ℤ) * dirichletXiOne p ^ 2 = -4 := by
  have heven : Even ((p - 1) / 2) := ⟨(p - 1) / 4, by omega⟩
  have hd2 := prime_mul_dirichletXiOne_sq_sub_pow_mul_dirichletYOne_sq (p := p) (by omega)
  rw [heven.neg_one_pow, one_mul] at hd2; linarith
end DirichletNormEquations
section CaseModFourOneAux
private lemma dirichlet_mod_eight {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1) :
    (dirichletYOne p : ZMod 8) ^ 2 - (p : ZMod 8) * (dirichletXiOne p : ZMod 8) ^ 2 = -4 := by
  have hd := dirichletYOne_sq_sub_prime_mul_dirichletXiOne_sq_of_mod_four_eq_one hp4
  simpa using (show ((dirichletYOne p ^ 2 - (p : ℤ) * dirichletXiOne p ^ 2 : ℤ) : ZMod 8) = -4 by
    rw [hd]; norm_cast)
private lemma two_dvd_yOne_and_xiOne_of_mod_eight_eq_one {p : ℕ} [Fact p.Prime]
    (hp8 : p % 8 = 1) : (2 : ℤ) ∣ dirichletYOne p ∧ (2 : ℤ) ∣ dirichletXiOne p := by
  have hmod := dirichlet_mod_eight (p := p) (by omega)
  rw [show (p : ZMod 8) = 1 by rw [← ZMod.natCast_mod p 8, hp8]; rfl] at hmod
  have hdec : ∀ Y X : ZMod 8, Y ^ 2 - 1 * X ^ 2 = -4 →
      ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2) Y = 0 ∧
        ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2) X = 0 := by decide
  obtain ⟨hY, hX⟩ := hdec (dirichletYOne p : ZMod 8) (dirichletXiOne p : ZMod 8) hmod
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp (by simpa using hY),
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp (by simpa using hX)⟩
/-- When $p \equiv 1 \pmod 8$ is prime, $2$ divides $y_1 = g(1)$. -/
theorem two_dvd_dirichletYOne_of_mod_eight_eq_one {p : ℕ} [Fact p.Prime] (hp8 : p % 8 = 1) :
    (2 : ℤ) ∣ dirichletYOne p := (two_dvd_yOne_and_xiOne_of_mod_eight_eq_one hp8).1
/-- When $p \equiv 1 \pmod 8$ is prime, $2$ divides $\xi_1 = f(1) / p$. -/
theorem two_dvd_dirichletXiOne_of_mod_eight_eq_one {p : ℕ} [Fact p.Prime] (hp8 : p % 8 = 1) :
    (2 : ℤ) ∣ dirichletXiOne p := (two_dvd_yOne_and_xiOne_of_mod_eight_eq_one hp8).2
/-- When $p \equiv 1 \pmod 8$ is prime, $y_1 = g(1)$ is even. -/
theorem even_dirichletYOne_of_mod_eight_eq_one {p : ℕ} [Fact p.Prime] (hp8 : p % 8 = 1) :
    Even (dirichletYOne p) := even_iff_two_dvd.mpr (two_dvd_dirichletYOne_of_mod_eight_eq_one hp8)
/-- When $p \equiv 1 \pmod 8$ is prime, $\xi_1 = f(1) / p$ is even. -/
theorem even_dirichletXiOne_of_mod_eight_eq_one {p : ℕ} [Fact p.Prime] (hp8 : p % 8 = 1) :
    Even (dirichletXiOne p) := even_iff_two_dvd.mpr (two_dvd_dirichletXiOne_of_mod_eight_eq_one hp8)
/-- **Negative Pell identity for $p \equiv 1 \pmod 8$**: $(y_1 / 2)^2 - p (\xi_1 / 2)^2 = -1$. -/
theorem half_dirichletYOne_sq_sub_prime_mul_half_dirichletXiOne_sq {p : ℕ} [Fact p.Prime]
    (hp8 : p % 8 = 1) : (dirichletYOne p / 2) ^ 2 - (p : ℤ) * (dirichletXiOne p / 2) ^ 2 = -1 := by
  have hy := Int.mul_ediv_cancel' (two_dvd_dirichletYOne_of_mod_eight_eq_one hp8)
  have hξ := Int.mul_ediv_cancel' (two_dvd_dirichletXiOne_of_mod_eight_eq_one hp8)
  have hd := dirichletYOne_sq_sub_prime_mul_dirichletXiOne_sq_of_mod_four_eq_one (p := p) (by omega)
  rw [← hy, ← hξ] at hd; linarith
/-- For a prime $p \equiv 1 \pmod 8$, $4$ divides $g(1)^2 + f(1)^2 / p$ in $\mathbb{Z}$. -/
theorem four_dvd_eval_one_dirichletPolyG_sq_add_div {p : ℕ} [Fact p.Prime] (hp8 : p % 8 = 1) :
    (4 : ℤ) ∣ (dirichletPolyG p).eval 1 ^ 2 + (dirichletPolyF p).eval 1 ^ 2 / (p : ℤ) := by
  have hp_ne : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hy := Int.mul_ediv_cancel' (two_dvd_dirichletYOne_of_mod_eight_eq_one hp8)
  have hξ := Int.mul_ediv_cancel' (two_dvd_dirichletXiOne_of_mod_eight_eq_one hp8)
  rw [← mul_dirichletXiOne (p := p) (by omega), show ((p : ℤ) * dirichletXiOne p) ^ 2 =
    (p : ℤ) * ((p : ℤ) * dirichletXiOne p ^ 2) by ring, Int.mul_ediv_cancel_left _ hp_ne,
    ← dirichletYOne_def, ← hy, ← hξ]
  exact ⟨(dirichletYOne p / 2) ^ 2 + (p : ℤ) * (dirichletXiOne p / 2) ^ 2, by ring⟩
/-- For a prime $p \equiv 1 \pmod 8$, $2p$ divides $f(1)\,g(1)$ in $\mathbb{Z}$. -/
theorem two_mul_prime_dvd_eval_one_dirichletPolyF_mul_eval_one_dirichletPolyG {p : ℕ}
    [Fact p.Prime] (hp8 : p % 8 = 1) :
    (2 * (p : ℤ)) ∣ (dirichletPolyF p).eval 1 * (dirichletPolyG p).eval 1 := by
  have hy := Int.mul_ediv_cancel' (two_dvd_dirichletYOne_of_mod_eight_eq_one hp8)
  have hξ := Int.mul_ediv_cancel' (two_dvd_dirichletXiOne_of_mod_eight_eq_one hp8)
  rw [← mul_dirichletXiOne (p := p) (by omega), ← dirichletYOne_def, ← hy, ← hξ]
  exact ⟨2 * (dirichletYOne p / 2) * (dirichletXiOne p / 2), by ring⟩
/-- Cubic coordinate $y_2 = y_1^3 + 3 p \xi_1^2 y_1 \in \mathbb{Z}$ for $p \equiv 5 \pmod 8$. -/
noncomputable def dirichletCubicY (p : ℕ) : ℤ :=
  dirichletYOne p ^ 3 + 3 * (p : ℤ) * dirichletXiOne p ^ 2 * dirichletYOne p
/-- Cubic coordinate $\xi_2 = p \xi_1^3 + 3 y_1^2 \xi_1 \in \mathbb{Z}$ for $p \equiv 5 \pmod 8$. -/
noncomputable def dirichletCubicXi (p : ℕ) : ℤ :=
  (p : ℤ) * dirichletXiOne p ^ 3 + 3 * dirichletYOne p ^ 2 * dirichletXiOne p
theorem dirichletCubicY_def (p : ℕ) : dirichletCubicY p =
    dirichletYOne p ^ 3 + 3 * (p : ℤ) * dirichletXiOne p ^ 2 * dirichletYOne p := by rfl
theorem dirichletCubicXi_def (p : ℕ) : dirichletCubicXi p =
    (p : ℤ) * dirichletXiOne p ^ 3 + 3 * dirichletYOne p ^ 2 * dirichletXiOne p := by rfl
/-- For a prime $p \equiv 5 \pmod 8$, the cubic coordinates satisfy $y_2^2 - p \xi_2^2 = -64$. -/
theorem dirichletCubicY_sq_sub_prime_mul_dirichletCubicXi_sq {p : ℕ} [Fact p.Prime]
    (hp8 : p % 8 = 5) : dirichletCubicY p ^ 2 - (p : ℤ) * dirichletCubicXi p ^ 2 = -64 := by
  have hd := dirichletYOne_sq_sub_prime_mul_dirichletXiOne_sq_of_mod_four_eq_one (p := p) (by omega)
  have hcube : dirichletCubicY p ^ 2 - (p : ℤ) * dirichletCubicXi p ^ 2 =
      (dirichletYOne p ^ 2 - (p : ℤ) * dirichletXiOne p ^ 2) ^ 3 := by
    rw [dirichletCubicY_def, dirichletCubicXi_def]; ring
  rw [hcube, hd]; norm_num
private lemma eight_dvd_cubicY_and_cubicXi {p : ℕ} [Fact p.Prime] (hp8 : p % 8 = 5) :
    (8 : ℤ) ∣ dirichletCubicY p ∧ (8 : ℤ) ∣ dirichletCubicXi p := by
  have hmod := dirichlet_mod_eight (p := p) (by omega)
  have hp_mod : (p : ZMod 8) = 5 := by rw [← ZMod.natCast_mod p 8, hp8]; rfl
  rw [hp_mod] at hmod
  have hdec : ∀ Y X : ZMod 8, Y ^ 2 - 5 * X ^ 2 = -4 →
      Y ^ 3 + 3 * 5 * X ^ 2 * Y = 0 ∧ 5 * X ^ 3 + 3 * Y ^ 2 * X = 0 := by decide
  obtain ⟨hY, hX⟩ := hdec (dirichletYOne p : ZMod 8) (dirichletXiOne p : ZMod 8) hmod
  exact ⟨by rw [show (8 : ℤ) = ((8 : ℕ) : ℤ) from rfl, ← ZMod.intCast_zmod_eq_zero_iff_dvd,
              dirichletCubicY_def]; push_cast; rwa [hp_mod],
         by rw [show (8 : ℤ) = ((8 : ℕ) : ℤ) from rfl, ← ZMod.intCast_zmod_eq_zero_iff_dvd,
              dirichletCubicXi_def]; push_cast; rwa [hp_mod]⟩
/-- When $p \equiv 5 \pmod 8$ is prime, $8$ divides $y_2 = y_1^3 + 3 p \xi_1^2 y_1$. -/
theorem eight_dvd_dirichletCubicY {p : ℕ} [Fact p.Prime] (hp8 : p % 8 = 5) :
    (8 : ℤ) ∣ dirichletCubicY p := (eight_dvd_cubicY_and_cubicXi hp8).1
/-- When $p \equiv 5 \pmod 8$ is prime, $8$ divides $\xi_2 = p \xi_1^3 + 3 y_1^2 \xi_1$. -/
theorem eight_dvd_dirichletCubicXi {p : ℕ} [Fact p.Prime] (hp8 : p % 8 = 5) :
    (8 : ℤ) ∣ dirichletCubicXi p := (eight_dvd_cubicY_and_cubicXi hp8).2
/-- **Negative Pell identity for $p \equiv 5 \pmod 8$**: $(y_2 / 8)^2 - p (\xi_2 / 8)^2 = -1$. -/
theorem eighth_dirichletCubicY_sq_sub_prime_mul_eighth_dirichletCubicXi_sq {p : ℕ} [Fact p.Prime]
    (hp8 : p % 8 = 5) :
    (dirichletCubicY p / 8) ^ 2 - (p : ℤ) * (dirichletCubicXi p / 8) ^ 2 = -1 := by
  have hy := Int.mul_ediv_cancel' (eight_dvd_dirichletCubicY hp8)
  have hξ := Int.mul_ediv_cancel' (eight_dvd_dirichletCubicXi hp8)
  have hd := dirichletCubicY_sq_sub_prime_mul_dirichletCubicXi_sq hp8
  rw [← hy, ← hξ] at hd; linarith
@[simp, grind =] theorem dirichletXiOne_five : dirichletXiOne 5 = 1 := by
  rw [dirichletXiOne_def, dirichletPolyF_five]; norm_num
@[simp, grind =] theorem dirichletYOne_five : dirichletYOne 5 = -1 := by
  rw [dirichletYOne_def, dirichletPolyG_five]; norm_num
@[simp, grind =] theorem dirichletCubicY_five : dirichletCubicY 5 = -16 := by
  rw [dirichletCubicY_def, dirichletYOne_five, dirichletXiOne_five]; norm_num
@[simp, grind =] theorem dirichletCubicXi_five : dirichletCubicXi 5 = 8 := by
  rw [dirichletCubicXi_def, dirichletYOne_five, dirichletXiOne_five]; norm_num
end CaseModFourOneAux
end ZMod
namespace Pell
section CaseModFourOneSolutions
private lemma pell_prop_of_neg_one {d u v : ℤ} (h : u ^ 2 - d * v ^ 2 = -1) :
    (u ^ 2 + d * v ^ 2) ^ 2 - d * (2 * u * v) ^ 2 = 1 := by
  linear_combination (u ^ 2 - d * v ^ 2 - 1) * h
private lemma one_lt_add_of_neg_pell {p : ℕ} [Fact p.Prime] {u v : ℤ}
    (h : u ^ 2 - (p : ℤ) * v ^ 2 = -1) : 1 < u ^ 2 + (p : ℤ) * v ^ 2 := by
  have hp_two : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hv0 : v ≠ 0 := fun h0 ↦ by rw [h0] at h; nlinarith [sq_nonneg u]
  have hv1 : 1 ≤ v ^ 2 := by have := sq_pos_of_ne_zero hv0; omega
  nlinarith [sq_nonneg u]
/-- Pell equation proof obligation for `Pell.cyclotomicSolModEightOne`. -/
theorem cyclotomicSolModEightOne_prop {p : ℕ} [Fact p.Prime] (hp8 : p % 8 = 1) :
    ((ZMod.dirichletYOne p / 2) ^ 2 + (p : ℤ) * (ZMod.dirichletXiOne p / 2) ^ 2) ^ 2 -
      (p : ℤ) * (2 * (ZMod.dirichletYOne p / 2) * (ZMod.dirichletXiOne p / 2)) ^ 2 = 1 :=
  pell_prop_of_neg_one (ZMod.half_dirichletYOne_sq_sub_prime_mul_half_dirichletXiOne_sq hp8)
/-- Explicit cyclotomic solution to $x^2 - p y^2 = 1$ for any prime $p \equiv 1 \pmod 8$. -/
noncomputable def cyclotomicSolModEightOne (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 1) :
    Pell.Solution₁ p :=
  Pell.Solution₁.mk ((ZMod.dirichletYOne p / 2) ^ 2 + (p : ℤ) * (ZMod.dirichletXiOne p / 2) ^ 2)
    (2 * (ZMod.dirichletYOne p / 2) * (ZMod.dirichletXiOne p / 2))
    (cyclotomicSolModEightOne_prop hp8)
theorem cyclotomicSolModEightOne_def (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 1) :
    cyclotomicSolModEightOne p hp8 =
      Pell.Solution₁.mk ((ZMod.dirichletYOne p / 2) ^ 2 + (p : ℤ) * (ZMod.dirichletXiOne p / 2) ^ 2)
        (2 * (ZMod.dirichletYOne p / 2) * (ZMod.dirichletXiOne p / 2))
        (cyclotomicSolModEightOne_prop hp8) := by rfl
@[simp, grind =] theorem x_cyclotomicSolModEightOne (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 1) :
    (cyclotomicSolModEightOne p hp8).x =
      (ZMod.dirichletYOne p / 2) ^ 2 + (p : ℤ) * (ZMod.dirichletXiOne p / 2) ^ 2 := by rfl
@[simp, grind =] theorem y_cyclotomicSolModEightOne (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 1) :
    (cyclotomicSolModEightOne p hp8).y =
      2 * (ZMod.dirichletYOne p / 2) * (ZMod.dirichletXiOne p / 2) := by rfl
/-- For every prime $p \equiv 1 \pmod 8$, `(Pell.cyclotomicSolModEightOne p hp8).x > 1`. -/
theorem one_lt_x_cyclotomicSolModEightOne (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 1) :
    1 < (cyclotomicSolModEightOne p hp8).x :=
  one_lt_add_of_neg_pell (ZMod.half_dirichletYOne_sq_sub_prime_mul_half_dirichletXiOne_sq hp8)
/-- For every prime $p \equiv 1 \pmod 8$, `(Pell.cyclotomicSolModEightOne p hp8).y ≠ 0`. -/
theorem y_cyclotomicSolModEightOne_ne_zero (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 1) :
    (cyclotomicSolModEightOne p hp8).y ≠ 0 :=
  Pell.Solution₁.y_ne_zero_of_one_lt_x (one_lt_x_cyclotomicSolModEightOne p hp8)
/-- Rational coordinate formula for `Pell.cyclotomicSolModEightOne` in terms of $f(1), g(1)$. -/
theorem ratCast_cyclotomicSolModEightOne (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 1) :
    (((cyclotomicSolModEightOne p hp8).x : ℚ), ((cyclotomicSolModEightOne p hp8).y : ℚ)) =
      ((1 / 4 : ℚ) * ((((ZMod.dirichletPolyG p).eval 1 : ℤ) : ℚ) ^ 2 +
          (((ZMod.dirichletPolyF p).eval 1 : ℤ) : ℚ) ^ 2 / p),
        ((((ZMod.dirichletPolyF p).eval 1 : ℤ) : ℚ) *
          (((ZMod.dirichletPolyG p).eval 1 : ℤ) : ℚ)) / (2 * p)) := by
  have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hy : (((ZMod.dirichletPolyG p).eval 1 : ℤ) : ℚ) =
      2 * ((ZMod.dirichletYOne p / 2 : ℤ) : ℚ) := by
    rw [← ZMod.dirichletYOne_def]
    exact_mod_cast (Int.mul_ediv_cancel' (ZMod.two_dvd_dirichletYOne_of_mod_eight_eq_one hp8)).symm
  have hf : (((ZMod.dirichletPolyF p).eval 1 : ℤ) : ℚ) =
      (p : ℚ) * (2 * ((ZMod.dirichletXiOne p / 2 : ℤ) : ℚ)) := by
    rw [← ZMod.mul_dirichletXiOne (p := p) (by omega), Int.cast_mul, Int.cast_natCast]; congr 1
    exact_mod_cast (Int.mul_ediv_cancel' (ZMod.two_dvd_dirichletXiOne_of_mod_eight_eq_one hp8)).symm
  rw [x_cyclotomicSolModEightOne, y_cyclotomicSolModEightOne, hy, hf]; push_cast
  exact Prod.ext (by field_simp; ring) (by field_simp)
/-- Pell equation proof obligation for `Pell.cyclotomicSolModEightFive`. -/
theorem cyclotomicSolModEightFive_prop {p : ℕ} [Fact p.Prime] (hp8 : p % 8 = 5) :
    ((ZMod.dirichletCubicY p / 8) ^ 2 + (p : ℤ) * (ZMod.dirichletCubicXi p / 8) ^ 2) ^ 2 -
      (p : ℤ) * (2 * (ZMod.dirichletCubicY p / 8) * (ZMod.dirichletCubicXi p / 8)) ^ 2 = 1 :=
  pell_prop_of_neg_one (ZMod.eighth_dirichletCubicY_sq_sub_prime_mul_eighth_dirichletCubicXi_sq hp8)
/-- Explicit cyclotomic solution to $x^2 - p y^2 = 1$ for any prime $p \equiv 5 \pmod 8$. -/
noncomputable def cyclotomicSolModEightFive (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 5) :
    Pell.Solution₁ p :=
  Pell.Solution₁.mk ((ZMod.dirichletCubicY p / 8) ^ 2 + (p : ℤ) * (ZMod.dirichletCubicXi p / 8) ^ 2)
    (2 * (ZMod.dirichletCubicY p / 8) * (ZMod.dirichletCubicXi p / 8))
    (cyclotomicSolModEightFive_prop hp8)
theorem cyclotomicSolModEightFive_def (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 5) :
    cyclotomicSolModEightFive p hp8 =
      Pell.Solution₁.mk
        ((ZMod.dirichletCubicY p / 8) ^ 2 + (p : ℤ) * (ZMod.dirichletCubicXi p / 8) ^ 2)
        (2 * (ZMod.dirichletCubicY p / 8) * (ZMod.dirichletCubicXi p / 8))
        (cyclotomicSolModEightFive_prop hp8) := by rfl
@[simp, grind =] theorem x_cyclotomicSolModEightFive (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 5) :
    (cyclotomicSolModEightFive p hp8).x =
      (ZMod.dirichletCubicY p / 8) ^ 2 + (p : ℤ) * (ZMod.dirichletCubicXi p / 8) ^ 2 := by rfl
@[simp, grind =] theorem y_cyclotomicSolModEightFive (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 5) :
    (cyclotomicSolModEightFive p hp8).y =
      2 * (ZMod.dirichletCubicY p / 8) * (ZMod.dirichletCubicXi p / 8) := by rfl
/-- For every prime $p \equiv 5 \pmod 8$, `(Pell.cyclotomicSolModEightFive p hp8).x > 1`. -/
theorem one_lt_x_cyclotomicSolModEightFive (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 5) :
    1 < (cyclotomicSolModEightFive p hp8).x :=
  one_lt_add_of_neg_pell
    (ZMod.eighth_dirichletCubicY_sq_sub_prime_mul_eighth_dirichletCubicXi_sq hp8)
/-- For every prime $p \equiv 5 \pmod 8$, `(Pell.cyclotomicSolModEightFive p hp8).y ≠ 0`. -/
theorem y_cyclotomicSolModEightFive_ne_zero (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 5) :
    (cyclotomicSolModEightFive p hp8).y ≠ 0 :=
  Pell.Solution₁.y_ne_zero_of_one_lt_x (one_lt_x_cyclotomicSolModEightFive p hp8)
/-- Rational coordinate formula for `Pell.cyclotomicSolModEightFive` in terms of $f(1), g(1)$. -/
theorem ratCast_cyclotomicSolModEightFive (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 5) :
    (((cyclotomicSolModEightFive p hp8).x : ℚ), ((cyclotomicSolModEightFive p hp8).y : ℚ)) =
      ((1 / 64 : ℚ) * (((((ZMod.dirichletPolyG p).eval 1 : ℤ) : ℚ) ^ 3 +
          3 * (((ZMod.dirichletPolyF p).eval 1 : ℤ) : ℚ) ^ 2 *
            (((ZMod.dirichletPolyG p).eval 1 : ℤ) : ℚ) / p) ^ 2 +
        p * ((((ZMod.dirichletPolyF p).eval 1 : ℤ) : ℚ) ^ 3 / (p : ℚ) ^ 2 +
          3 * (((ZMod.dirichletPolyG p).eval 1 : ℤ) : ℚ) ^ 2 *
            (((ZMod.dirichletPolyF p).eval 1 : ℤ) : ℚ) / p) ^ 2),
      (1 / 32 : ℚ) * ((((ZMod.dirichletPolyG p).eval 1 : ℤ) : ℚ) ^ 3 +
          3 * (((ZMod.dirichletPolyF p).eval 1 : ℤ) : ℚ) ^ 2 *
            (((ZMod.dirichletPolyG p).eval 1 : ℤ) : ℚ) / p) *
        ((((ZMod.dirichletPolyF p).eval 1 : ℤ) : ℚ) ^ 3 / (p : ℚ) ^ 2 +
          3 * (((ZMod.dirichletPolyG p).eval 1 : ℤ) : ℚ) ^ 2 *
            (((ZMod.dirichletPolyF p).eval 1 : ℤ) : ℚ) / p)) := by
  have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hy2 : 8 * ((ZMod.dirichletCubicY p / 8 : ℤ) : ℚ) = (ZMod.dirichletCubicY p : ℚ) := by
    exact_mod_cast Int.mul_ediv_cancel' (ZMod.eight_dvd_dirichletCubicY hp8)
  have hξ2 : 8 * ((ZMod.dirichletCubicXi p / 8 : ℤ) : ℚ) = (ZMod.dirichletCubicXi p : ℚ) := by
    exact_mod_cast Int.mul_ediv_cancel' (ZMod.eight_dvd_dirichletCubicXi hp8)
  have hy2_eq : ((((ZMod.dirichletPolyG p).eval 1 : ℤ) : ℚ) ^ 3 +
      3 * (((ZMod.dirichletPolyF p).eval 1 : ℤ) : ℚ) ^ 2 *
        (((ZMod.dirichletPolyG p).eval 1 : ℤ) : ℚ) / p) = (ZMod.dirichletCubicY p : ℚ) := by
    rw [← ZMod.mul_dirichletXiOne (p := p) (by omega), ← ZMod.dirichletYOne_def,
      ZMod.dirichletCubicY_def]; push_cast; field_simp
  have hξ2_eq : ((((ZMod.dirichletPolyF p).eval 1 : ℤ) : ℚ) ^ 3 / (p : ℚ) ^ 2 +
      3 * (((ZMod.dirichletPolyG p).eval 1 : ℤ) : ℚ) ^ 2 *
        (((ZMod.dirichletPolyF p).eval 1 : ℤ) : ℚ) / p) = (ZMod.dirichletCubicXi p : ℚ) := by
    rw [← ZMod.mul_dirichletXiOne (p := p) (by omega), ← ZMod.dirichletYOne_def,
      ZMod.dirichletCubicXi_def]; push_cast; field_simp
  rw [hy2_eq, hξ2_eq, ← hy2, ← hξ2, x_cyclotomicSolModEightFive, y_cyclotomicSolModEightFive]
  push_cast; ext <;> ring
local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩
/-- Concrete evaluation at $p = 5$: `(Pell.cyclotomicSolModEightFive 5 rfl).x = 9`. -/
theorem x_cyclotomicSolModEightFive_five :
    (cyclotomicSolModEightFive 5 rfl).x = 9 := by
  rw [x_cyclotomicSolModEightFive, ZMod.dirichletCubicY_five, ZMod.dirichletCubicXi_five]; norm_num
/-- Concrete evaluation at $p = 5$: `(Pell.cyclotomicSolModEightFive 5 rfl).y = -4`. -/
theorem y_cyclotomicSolModEightFive_five :
    (cyclotomicSolModEightFive 5 rfl).y = -4 := by
  rw [y_cyclotomicSolModEightFive, ZMod.dirichletCubicY_five, ZMod.dirichletCubicXi_five]; norm_num
end CaseModFourOneSolutions
end Pell
end Papers.arxiv_1110_4445
