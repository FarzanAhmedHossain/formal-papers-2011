module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali S. Janfada, Sajad Salami, Andrej Dujella,
   and Juan C. Peral, "On the high rank π/3 and 2π/3-congruent number elliptic curves",
   arXiv:1102.4291v2 (2014-12-15), https://arxiv.org/abs/1102.4291. Original paper copyright (c)
   2011–2014 the authors, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4 (licensed
   under Apache-2.0); no endorsement by the original authors is implied.
   See README.md.
-/

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.PadicValNat
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Papers.arxiv_1102_4291.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.FinitelyGenerated

/-!
# Explicit $2$-Descent Rank and Linear-Independence Engine for $E_{n,\theta}$

Reusable $2$-descent lower-bound and $\mathbb{Z}$-linear-independence machinery for elliptic curves
with full rational $2$-torsion over $\mathbb{Q}$, specialized to $E_{n,\theta}$ and the Section 3.3
birational curve $E_Q$ in `arXiv:1102.4291v2`.

## Main declarations

* `Papers.arxiv_1102_4291.card_range_μ_curve`: exact order
  $\#\mathrm{im}(\mu) = 2^{r_\theta(n) + 2}$.
* `Papers.arxiv_1102_4291.evalRootMHom`, `evalZeroMHom`, `evalPosMHom`: square-class evaluation
  homomorphisms at rational roots of $f(x)$.
* `Papers.arxiv_1102_4291.ratSignChar`, `ratPrimeParityChar`, `rat_padicValNat_parity_eq_of_div`,
  `toAdd_ratPrimeParityChar_mk_div`: sign and $p$-adic valuation parity characters on
  $\mathbb{Q}^\times / (\mathbb{Q}^\times)^2$ with fast fraction evaluation.
* `Papers.arxiv_1102_4291.zeroSignChar`, `posSignChar`, `zeroPrimeChar`, `posPrimeChar`:
  `ZMod 2`-valued characters on `(curve r s n).toAffine.M` with evaluations on `torsionOrigin`,
  `torsionPos`, and `.some x y hns` ($y \neq 0$).
* `Papers.arxiv_1102_4291.rank_and_linearIndependent_of_zmod2_matrix`: master $\mathbb{F}_2$-matrix
  witness theorem for $\mathbb{Z}$-linear independence, infinite order, and
  $k \le r_\theta(n) \le s_\theta(n)$.
* `Papers.arxiv_1102_4291.rank_and_linearIndependent_of_fullTwoTorsion`: general full-$2$-torsion
  $\mathbb{F}_2$-matrix witness theorem for any elliptic curve over $\mathbb{Q}$ in
  characteristic-$\neq 2$ normal form with three distinct rational $2$-torsion roots.

## Source correspondence

* `main.tex` (`arXiv:1102.4291v2`), Sections 3 and 4.
-/

public section

open WeierstrassCurve Polynomial

namespace Papers.arxiv_1102_4291

/-! ### Exact cardinality of the $2$-descent image -/

section DescentImageSize

private theorem card_ker_nsmul_two_curve_any [inst : DecidableEq ℚ] {r : ℕ} {s : ℤ} {n : ℕ}
    (hrs : IsRationalCosine r s) (hn : 0 < n) :
    Nat.card (nsmulAddMonoidHom (α := (curve r s n).toAffine.Point) 2).ker = 4 := by
  obtain rfl : inst = instDecidableEqRat := Subsingleton.elim _ _
  exact card_ker_nsmul_two_curve hrs hn

private theorem finrank_curve_eq_mordellWeilRank [inst : DecidableEq ℚ] (r : ℕ) (s : ℤ) (n : ℕ) :
    Module.finrank ℤ (curve r s n).toAffine.Point = mordellWeilRank r s n := by
  obtain rfl : inst = instDecidableEqRat := Subsingleton.elim _ _
  exact (mordellWeilRank_def r s n).symm

private theorem card_range_μ_curve_any [inst : DecidableEq ℚ] {r : ℕ} {s : ℤ} {n : ℕ}
    (hrs : IsRationalCosine r s) (hn : 0 < n) :
    Nat.card (@WeierstrassCurve.Affine.μ ℚ _ (curve r s n).toAffine _
      inst (isElliptic_curve hrs hn)).range = 2 ^ (mordellWeilRank r s n + 2) := by
  obtain rfl : inst = fun a b ↦ Classical.propDecidable (a = b) := Subsingleton.elim _ _
  have hfg : @AddGroup.FG (curve r s n).toAffine.Point
      (@AddCommGroup.toAddGroup _ (@WeierstrassCurve.Affine.Point.instAddCommGroup ℚ _
        (curve r s n).toAffine (fun a b ↦ Classical.propDecidable (a = b)))) :=
    @WeierstrassCurve.Affine.fg_point_of_numberField ℚ _ _
      (fun a b ↦ Classical.propDecidable (a = b)) (curve r s n).toAffine (isElliptic_curve hrs hn)
  have h := @WeierstrassCurve.Affine.card_range_μ ℚ _ (curve r s n).toAffine
    (isElliptic_curve hrs hn) _ hfg
  rw [card_ker_nsmul_two_curve_any (inst := fun a b ↦ Classical.propDecidable (a = b)) hrs hn,
    finrank_curve_eq_mordellWeilRank (inst := fun a b ↦ Classical.propDecidable (a = b)) r s n]
    at h
  rw [h, show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_add]
/-- The image of the $2$-descent map $\mu$ on `curve r s n` has exact cardinality
$2^{r_\theta^g(n) + 2}$. -/
theorem card_range_μ_curve {r : ℕ} {s : ℤ} {n : ℕ} (hrs : IsRationalCosine r s) (hn : 0 < n) :
    Nat.card (@WeierstrassCurve.Affine.μ ℚ _ (curve r s n).toAffine _
      instDecidableEqRat (isElliptic_curve hrs hn)).range = 2 ^ (mordellWeilRank r s n + 2) :=
  card_range_μ_curve_any (inst := instDecidableEqRat) hrs hn
end DescentImageSize

/-! ### Root-evaluation homomorphisms on square classes -/

section RootEvaluation

/-- Square-class evaluation homomorphism `W.M →* Kˣ ⧸ (Kˣ)²` at a root `e : K` of `W.f`. -/
noncomputable def evalRootMHom {K : Type*} [Field K] {W : WeierstrassCurve.Affine K}
    {e : K} (he : W.f.eval e = 0) : W.M →* Kˣ ⧸ (powMonoidHom 2 : Kˣ →* Kˣ).range :=
  let f := (AdjoinRoot.lift (RingHom.id K) e (by simpa using he)).toMonoidHom
  QuotientGroup.map _ _ (Units.map f) (by
    rintro _ ⟨v, rfl⟩
    exact ⟨Units.map f v, by simp only [powMonoidHom_apply]; exact (map_pow _ v 2).symm⟩)

theorem evalRootMHom_def {K : Type*} [Field K] {W : WeierstrassCurve.Affine K}
    {e : K} (he : W.f.eval e = 0) : evalRootMHom he =
      let f := (AdjoinRoot.lift (RingHom.id K) e (by simpa using he)).toMonoidHom
      QuotientGroup.map _ _ (Units.map f) (by
        rintro _ ⟨v, rfl⟩
        exact ⟨Units.map f v, by simp only [powMonoidHom_apply]; exact (map_pow _ v 2).symm⟩) := by
  rw [evalRootMHom]

@[simp, grind =] theorem evalRootMHom_mk {K : Type*} [Field K] {W : WeierstrassCurve.Affine K}
    {e : K} (he : W.f.eval e = 0) (u : W.Aˣ) :
    evalRootMHom he (QuotientGroup.mk u) = QuotientGroup.mk
      (Units.map (AdjoinRoot.lift (RingHom.id K) e (by simpa using he)).toMonoidHom u) := by
  rw [evalRootMHom]; exact QuotientGroup.map_mk _ _ _ _ u

private theorem evalRootMHom_mk_of_eq {K : Type*} [Field K] {W : WeierstrassCurve.Affine K}
    {e : K} (he : W.f.eval e = 0) {u : W.Aˣ} {p : K[X]} {v : Kˣ}
    (hu : (u : W.A) = AdjoinRoot.mk W.f p) (hv : (v : K) = p.eval e) :
    evalRootMHom he (QuotientGroup.mk u) = QuotientGroup.mk v := by
  rw [evalRootMHom_mk]; congr 1; ext
  change AdjoinRoot.lift (RingHom.id K) e (by simpa using he) (u : W.A) = (v : K)
  rw [hu, AdjoinRoot.lift_mk, Polynomial.eval₂_id, hv]

/-- Evaluation of `evalRootMHom` on `μ (ofAdd (.some x y hns))` whenever `x ≠ e`. -/
theorem evalRootMHom_mu_of_ne {K : Type*} [Field K] {W : WeierstrassCurve.Affine K}
    [W.IsElliptic] [W.IsCharNeTwoNF] [DecidableEq K]
    {e : K} (he : W.f.eval e = 0) {x y : K} (hns : W.Nonsingular x y) (hne : x ≠ e) :
    evalRootMHom he (W.μ (Multiplicative.ofAdd (.some x y hns))) =
      QuotientGroup.mk (Units.mk0 (x - e) (sub_ne_zero.mpr hne)) := by
  rw [W.μ_apply, W.μ₀_some]
  by_cases hx : W.f.eval x = 0
  · rw [W.μX_of_eval_f_eq_zero hx]
    have hmul := congrArg (eval e) (W.f_eq_mul_of_eval_eq_zero hx)
    rw [he, eval_mul, eval_sub, eval_X, eval_C] at hmul
    have hcof : (W.fCofactor x).eval e = 0 :=
      (mul_eq_zero.mp hmul.symm).resolve_right (sub_ne_zero.mpr hne.symm)
    exact evalRootMHom_mk_of_eq he (p := C x - X + W.fCofactor x) rfl (by simp [hcof])
  · rw [W.μX_of_eval_f_ne_zero hx]
    exact evalRootMHom_mk_of_eq he (p := C x - X) rfl (by simp)

/-- Evaluation of `evalRootMHom` on `μ (ofAdd (.some e y hns))` at the root `e` itself. -/
theorem evalRootMHom_mu_self {K : Type*} [Field K] {W : WeierstrassCurve.Affine K}
    [W.IsElliptic] [W.IsCharNeTwoNF] [DecidableEq K]
    {e y : K} (he : W.f.eval e = 0) (hns : W.Nonsingular e y) :
    evalRootMHom he (W.μ (Multiplicative.ofAdd (.some e y hns))) =
      QuotientGroup.mk (Units.mk0 (3 * e ^ 2 + 2 * W.a₂ * e + W.a₄) (W.deriv_f_ne_zero he)) := by
  rw [W.μ_apply, W.μ₀_some, W.μX_of_eval_f_eq_zero he]
  exact evalRootMHom_mk_of_eq he (p := C e - X + W.fCofactor e) rfl
    (by simp [W.eval_fCofactor_self])

/-- The rational number `0` is a root of `(curve r s n).toAffine.f`. -/
theorem eval_f_curve_zero (r : ℕ) (s : ℤ) (n : ℕ) : (curve r s n).toAffine.f.eval 0 = 0 := by
  rw [f_curve_eq]; simp
/-- The rational number `((r : ℚ) - s) * n` is a root of `(curve r s n).toAffine.f`. -/
theorem eval_f_curve_pos (r : ℕ) (s : ℤ) (n : ℕ) :
    (curve r s n).toAffine.f.eval (((r : ℚ) - s) * n) = 0 := by rw [f_curve_eq]; simp
/-- Square-class evaluation homomorphism at the root `0` of `(curve r s n).toAffine.f`. -/
noncomputable def evalZeroMHom (r : ℕ) (s : ℤ) (n : ℕ) :
    (curve r s n).toAffine.M →* ℚˣ ⧸ (powMonoidHom 2 : ℚˣ →* ℚˣ).range :=
  evalRootMHom (eval_f_curve_zero r s n)
theorem evalZeroMHom_def (r : ℕ) (s : ℤ) (n : ℕ) :
    evalZeroMHom r s n = evalRootMHom (eval_f_curve_zero r s n) := by
  rw [evalZeroMHom]
theorem evalZeroMHom_apply (r : ℕ) (s : ℤ) (n : ℕ) (m : (curve r s n).toAffine.M) :
    evalZeroMHom r s n m = evalRootMHom (eval_f_curve_zero r s n) m := by
  rw [evalZeroMHom]
/-- Square-class evaluation homomorphism at `((r : ℚ) - s) * n` on `(curve r s n).toAffine.f`. -/
noncomputable def evalPosMHom (r : ℕ) (s : ℤ) (n : ℕ) :
    (curve r s n).toAffine.M →* ℚˣ ⧸ (powMonoidHom 2 : ℚˣ →* ℚˣ).range :=
  evalRootMHom (eval_f_curve_pos r s n)
theorem evalPosMHom_def (r : ℕ) (s : ℤ) (n : ℕ) :
    evalPosMHom r s n = evalRootMHom (eval_f_curve_pos r s n) := by
  rw [evalPosMHom]
theorem evalPosMHom_apply (r : ℕ) (s : ℤ) (n : ℕ) (m : (curve r s n).toAffine.M) :
    evalPosMHom r s n m = evalRootMHom (eval_f_curve_pos r s n) m := by
  rw [evalPosMHom]
end RootEvaluation

/-! ### Sign and $p$-adic valuation parity characters on $\mathbb{Q}^\times / (\mathbb{Q}^\times)^2$
-/

section RationalCharacters

/-- Sign character on $\mathbb{Q}^\times / (\mathbb{Q}^\times)^2$ sending negative classes to `1`
and positive classes to `0` in `ZMod 2`. -/
def ratSignChar : ℚˣ ⧸ (powMonoidHom 2 : ℚˣ →* ℚˣ).range →* Multiplicative (ZMod 2) :=
  let F : ℚˣ →* Multiplicative (ZMod 2) :=
    { toFun := fun u ↦ Multiplicative.ofAdd (if (u : ℚ) < 0 then (1 : ZMod 2) else 0)
      map_one' := by simp
      map_mul' := fun u v ↦ congrArg Multiplicative.ofAdd (by
        rcases lt_or_gt_of_ne u.ne_zero with hu | hu <;>
          rcases lt_or_gt_of_ne v.ne_zero with hv | hv <;>
          · rw [Units.val_mul]; split_ifs <;> first | decide | (exfalso; nlinarith)) }
  QuotientGroup.lift _ F fun _ ⟨v, hv⟩ ↦ by
    rw [MonoidHom.mem_ker, ← hv, powMonoidHom_apply]
    simp only [F, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_pow_eq_pow_val]
    have hpos : ¬ ((v : ℚ) ^ 2 < 0) := not_lt.mpr (sq_nonneg _)
    simp [hpos]

@[simp, grind =] theorem toAdd_ratSignChar_mk (u : ℚˣ) :
    Multiplicative.toAdd (ratSignChar (QuotientGroup.mk u)) =
      if (u : ℚ) < 0 then (1 : ZMod 2) else 0 := by
  dsimp only [ratSignChar]; rw [QuotientGroup.lift_mk]; rfl

/-- Modulo-$2$ $p$-adic valuation invariance under unreduced rational representation `q = a / b`. -/
theorem rat_padicValNat_parity_eq_of_div {p : ℕ} [Fact p.Prime] {q : ℚ} (hq0 : q ≠ 0)
    {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (hq : q = a / b) :
    ((padicValNat p q.num.natAbs + padicValNat p q.den : ℕ) : ZMod 2) =
      ((padicValNat p a.natAbs + padicValNat p b.natAbs : ℕ) : ZMod 2) := by
  have hcross_z : q.num * b = a * q.den := by
    exact_mod_cast (div_eq_div_iff (Nat.cast_ne_zero.mpr q.den_nz)
      (Int.cast_ne_zero.mpr hb)).mp ((Rat.num_div_den q).trans hq)
  have hcross_n : q.num.natAbs * b.natAbs = a.natAbs * q.den := by
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using congrArg Int.natAbs hcross_z
  have hmul : padicValNat p q.num.natAbs + padicValNat p b.natAbs =
      padicValNat p a.natAbs + padicValNat p q.den := by
    simp only [Nat.padicValNat_def]
    rw [← Nat.multiplicity_mul (Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hq0))
      (Int.natAbs_ne_zero.mpr hb), hcross_n,
      Nat.multiplicity_mul (Int.natAbs_ne_zero.mpr ha) q.den_nz]
  have hZ := congrArg ((↑) : ℕ → ZMod 2) hmul
  have h2 : (2 : ZMod 2) = 0 := rfl
  push_cast at hZ ⊢
  linear_combination hZ + ((padicValNat p q.den : ZMod 2) - (padicValNat p b.natAbs : ZMod 2)) * h2

/-- The $p$-adic valuation parity character on $\mathbb{Q}^\times / (\mathbb{Q}^\times)^2$,
sending a rational unit $u$ to $v_p(u) \bmod 2$. -/
noncomputable def ratPrimeParityChar (p : ℕ) [Fact p.Prime] :
    ℚˣ ⧸ (powMonoidHom 2 : ℚˣ →* ℚˣ).range →* Multiplicative (ZMod 2) :=
  let F : ℚˣ →* Multiplicative (ZMod 2) :=
    { toFun := fun u ↦ Multiplicative.ofAdd
        ((padicValNat p (u : ℚ).num.natAbs + padicValNat p (u : ℚ).den : ℕ) : ZMod 2)
      map_one' := by simp [Nat.padicValNat_def]
      map_mul' := fun u v ↦ congrArg Multiplicative.ofAdd (by
        have hu_n := Rat.num_ne_zero.mpr u.ne_zero; have hv_n := Rat.num_ne_zero.mpr v.ne_zero
        have hu_d : ((u : ℚ).den : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (u : ℚ).den_nz
        have hv_d : ((v : ℚ).den : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (v : ℚ).den_nz
        have huv_eq : ((u * v : ℚˣ) : ℚ) = (((u : ℚ).num * (v : ℚ).num : ℤ) : ℚ) /
            ((((u : ℚ).den : ℤ) * (v : ℚ).den : ℤ) : ℚ) := by
          conv_lhs => rw [Units.val_mul, ← Rat.num_div_den (u : ℚ), ← Rat.num_div_den (v : ℚ)]
          rw [div_mul_div_comm]; push_cast; rfl
        rw [rat_padicValNat_parity_eq_of_div (u * v).ne_zero (mul_ne_zero hu_n hv_n)
          (mul_ne_zero hu_d hv_d) huv_eq]
        simp only [Nat.padicValNat_def, Int.natAbs_mul, Int.natAbs_natCast]
        rw [Nat.multiplicity_mul (Int.natAbs_ne_zero.mpr hu_n) (Int.natAbs_ne_zero.mpr hv_n),
          Nat.multiplicity_mul (u : ℚ).den_nz (v : ℚ).den_nz]
        dsimp only [toAdd_ofAdd]; push_cast; ring) }
  QuotientGroup.lift _ F fun _ ⟨v, hv⟩ ↦ by
    rw [MonoidHom.mem_ker, ← hv, powMonoidHom_apply, sq, F.map_mul, ← ofAdd_toAdd (F v),
      ← ofAdd_add]
    have h2 : (2 : ZMod 2) = 0 := rfl
    have hs : Multiplicative.toAdd (F v) + Multiplicative.toAdd (F v) = 0 := by
      linear_combination (Multiplicative.toAdd (F v)) * h2
    rw [hs]; rfl

@[simp, grind =] theorem toAdd_ratPrimeParityChar_mk (p : ℕ) [Fact p.Prime] (u : ℚˣ) :
    Multiplicative.toAdd (ratPrimeParityChar p (QuotientGroup.mk u)) =
      ((padicValNat p (u : ℚ).num.natAbs + padicValNat p (u : ℚ).den : ℕ) : ZMod 2) := by
  dsimp only [ratPrimeParityChar]; rw [QuotientGroup.lift_mk]; rfl

/-- Evaluation of `ratPrimeParityChar` on any unreduced nonzero fraction `a / b`. -/
theorem toAdd_ratPrimeParityChar_mk_of_div {p : ℕ} [Fact p.Prime] {u : ℚˣ} {a b : ℤ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hu : (u : ℚ) = a / b) :
    Multiplicative.toAdd (ratPrimeParityChar p (QuotientGroup.mk u)) =
      ((padicValNat p a.natAbs + padicValNat p b.natAbs : ℕ) : ZMod 2) := by
  rw [toAdd_ratPrimeParityChar_mk]; exact rat_padicValNat_parity_eq_of_div u.ne_zero ha hb hu

/-- Fast evaluation of `padicValNat p a` from `a = p ^ e * m` with `m % p ≠ 0`. -/
theorem padicValNat_eq_of_eq_pow_mul {p a m e : ℕ} [hp : Fact p.Prime]
    (ha : a = p ^ e * m) (hm : m % p ≠ 0) : padicValNat p a = e := by
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm
  rw [ha, Nat.padicValNat_def, multiplicity_base_pow_mul hp.out.one_lt hm0 e,
    multiplicity_eq_zero_of_not_dvd (Nat.dvd_iff_mod_eq_zero.not.mpr hm), zero_add]

private lemma padicValNat_natAbs_of_int_pow_mul {p : ℕ} [hp : Fact p.Prime] {a m : ℤ} {e : ℕ}
    (ha : a = (p : ℤ) ^ e * m) (hm : m % p ≠ 0) : a ≠ 0 ∧ padicValNat p a.natAbs = e := by
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm
  have hmod : m.natAbs % p ≠ 0 := fun h ↦
    hm (Int.emod_eq_zero_of_dvd (Int.natCast_dvd.mpr (Nat.dvd_of_mod_eq_zero h)))
  exact ⟨by rw [ha]; exact mul_ne_zero (pow_ne_zero _ (Int.natCast_ne_zero.mpr hp.out.ne_zero)) hm0,
    padicValNat_eq_of_eq_pow_mul (by rw [ha, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast])
      hmod⟩

/-- Fast evaluation of `ratPrimeParityChar` on any fraction `a / b` with explicit `p`-power
factorizations `a = p ^ e_a * m_a`, `b = p ^ e_b * m_b`, and `m_a % p ≠ 0`, `m_b % p ≠ 0`. -/
theorem toAdd_ratPrimeParityChar_mk_div {p : ℕ} [Fact p.Prime] {u : ℚˣ}
    {a b m_a m_b : ℤ} {e_a e_b : ℕ}
    (ha : a = (p : ℤ) ^ e_a * m_a) (hb : b = (p : ℤ) ^ e_b * m_b)
    (hma : m_a % p ≠ 0) (hmb : m_b % p ≠ 0) (hu : (u : ℚ) = a / b) :
    Multiplicative.toAdd (ratPrimeParityChar p (QuotientGroup.mk u)) =
      ((e_a + e_b : ℕ) : ZMod 2) := by
  obtain ⟨ha0, hva⟩ := padicValNat_natAbs_of_int_pow_mul ha hma
  obtain ⟨hb0, hvb⟩ := padicValNat_natAbs_of_int_pow_mul hb hmb
  rw [toAdd_ratPrimeParityChar_mk_of_div ha0 hb0 hu, hva, hvb]

end RationalCharacters

/-! ### Characters on `(curve r s n).toAffine.M` and point evaluations -/

section CurveCharacters

/-- Sign character on `(curve r s n).toAffine.M` obtained via evaluation at `x = 0`. -/
noncomputable def zeroSignChar (r : ℕ) (s : ℤ) (n : ℕ) :
    (curve r s n).toAffine.M →* Multiplicative (ZMod 2) := ratSignChar.comp (evalZeroMHom r s n)
theorem zeroSignChar_def (r : ℕ) (s : ℤ) (n : ℕ) :
    zeroSignChar r s n = ratSignChar.comp (evalZeroMHom r s n) := by
  rw [zeroSignChar]
@[simp, grind =] theorem zeroSignChar_apply (r : ℕ) (s : ℤ) (n : ℕ) (m : (curve r s n).toAffine.M) :
    zeroSignChar r s n m = ratSignChar (evalZeroMHom r s n m) := by
  rw [zeroSignChar]; rfl
/-- Sign character on `(curve r s n).toAffine.M` obtained via evaluation at `x = (r - s) n`. -/
noncomputable def posSignChar (r : ℕ) (s : ℤ) (n : ℕ) :
    (curve r s n).toAffine.M →* Multiplicative (ZMod 2) := ratSignChar.comp (evalPosMHom r s n)
theorem posSignChar_def (r : ℕ) (s : ℤ) (n : ℕ) :
    posSignChar r s n = ratSignChar.comp (evalPosMHom r s n) := by
  rw [posSignChar]
@[simp, grind =] theorem posSignChar_apply (r : ℕ) (s : ℤ) (n : ℕ) (m : (curve r s n).toAffine.M) :
    posSignChar r s n m = ratSignChar (evalPosMHom r s n m) := by
  rw [posSignChar]; rfl
/-- Parity of $v_p$ character on `(curve r s n).toAffine.M` obtained via evaluation at `x = 0`. -/
noncomputable def zeroPrimeChar (r : ℕ) (s : ℤ) (n : ℕ) (p : ℕ) [Fact p.Prime] :
    (curve r s n).toAffine.M →* Multiplicative (ZMod 2) :=
  (ratPrimeParityChar p).comp (evalZeroMHom r s n)
theorem zeroPrimeChar_def (r : ℕ) (s : ℤ) (n : ℕ) (p : ℕ) [Fact p.Prime] :
    zeroPrimeChar r s n p = (ratPrimeParityChar p).comp (evalZeroMHom r s n) := by
  rw [zeroPrimeChar]
@[simp, grind =] theorem zeroPrimeChar_apply (r : ℕ) (s : ℤ) (n : ℕ) (p : ℕ) [Fact p.Prime]
    (m : (curve r s n).toAffine.M) :
    zeroPrimeChar r s n p m = ratPrimeParityChar p (evalZeroMHom r s n m) := by
  rw [zeroPrimeChar]; rfl
/-- Parity of $v_p$ character on `(curve r s n).toAffine.M` via evaluation at `x = (r - s) n`. -/
noncomputable def posPrimeChar (r : ℕ) (s : ℤ) (n : ℕ) (p : ℕ) [Fact p.Prime] :
    (curve r s n).toAffine.M →* Multiplicative (ZMod 2) :=
  (ratPrimeParityChar p).comp (evalPosMHom r s n)
theorem posPrimeChar_def (r : ℕ) (s : ℤ) (n : ℕ) (p : ℕ) [Fact p.Prime] :
    posPrimeChar r s n p = (ratPrimeParityChar p).comp (evalPosMHom r s n) := by
  rw [posPrimeChar]
@[simp, grind =] theorem posPrimeChar_apply (r : ℕ) (s : ℤ) (n : ℕ) (p : ℕ) [Fact p.Prime]
    (m : (curve r s n).toAffine.M) :
    posPrimeChar r s n p m = ratPrimeParityChar p (evalPosMHom r s n m) := by
  rw [posPrimeChar]; rfl

private lemma zmod_two_padic_mul_sq {p k n : ℕ} [Fact p.Prime] (hk : k ≠ 0) (hn : n ≠ 0) :
    (padicValNat p (k * n ^ 2) : ZMod 2) = (padicValNat p k : ZMod 2) := by
  simp only [Nat.padicValNat_def]
  rw [Nat.multiplicity_mul hk (pow_ne_zero 2 hn), Nat.multiplicity_pow]
  have h2 : (2 : ZMod 2) = 0 := rfl
  push_cast; linear_combination (multiplicity p n : ZMod 2) * h2
private lemma toAdd_ratPrimeParityChar_mk_int {p : ℕ} [Fact p.Prime] {u : ℚˣ} {a : ℤ}
    (ha : a ≠ 0) (hu : (u : ℚ) = a) : Multiplicative.toAdd
      (ratPrimeParityChar p (QuotientGroup.mk u)) = (padicValNat p a.natAbs : ZMod 2) := by
  rw [toAdd_ratPrimeParityChar_mk_of_div ha one_ne_zero (by simp [hu])]; simp [Nat.padicValNat_def]
private lemma curve_pos_root_pos {r : ℕ} {s : ℤ} {n : ℕ}
    (hrs : IsRationalCosine r s) (hn : 0 < n) : (0 : ℚ) < ((r : ℚ) - s) * n :=
  mul_pos (by exact_mod_cast hrs.r_sub_s_pos) (Nat.cast_pos.mpr hn)
private lemma curve_x_ne_of_y_ne_zero {r : ℕ} {s : ℤ} {n : ℕ} {x y : ℚ}
    (hns : (curve r s n).toAffine.Nonsingular x y) (hy : y ≠ 0) :
    x ≠ 0 ∧ x ≠ ((r : ℚ) - s) * n := by
  have hfe := ((curve r s n).toAffine.equation_iff_eval_f_eq_sq x y).mp hns.1
  refine ⟨?_, ?_⟩ <;> intro h <;> subst h
  · rw [eval_f_curve_zero] at hfe; exact hy (sq_eq_zero_iff.mp hfe.symm)
  · rw [eval_f_curve_pos] at hfe; exact hy (sq_eq_zero_iff.mp hfe.symm)
private lemma evalZeroMHom_mu_some_of_ne {r : ℕ} {s : ℤ} {n : ℕ} (hrs : IsRationalCosine r s)
    (hn : 0 < n) {x y : ℚ} (hns : (curve r s n).toAffine.Nonsingular x y) (hx : x ≠ 0) :
    ∃ u : ℚˣ, (u : ℚ) = x ∧ evalZeroMHom r s n (@WeierstrassCurve.Affine.μ ℚ _
      (curve r s n).toAffine _ instDecidableEqRat (isElliptic_curve hrs hn)
      (Multiplicative.ofAdd (.some x y hns))) = QuotientGroup.mk u := by
  have : (curve r s n).IsElliptic := isElliptic_curve hrs hn
  rw [evalZeroMHom_apply, evalRootMHom_mu_of_ne (eval_f_curve_zero r s n) hns hx]
  exact ⟨_, by simp, rfl⟩
private lemma evalPosMHom_mu_some_of_ne {r : ℕ} {s : ℤ} {n : ℕ} (hrs : IsRationalCosine r s)
    (hn : 0 < n) {x y : ℚ} (hns : (curve r s n).toAffine.Nonsingular x y)
    (hx : x ≠ ((r : ℚ) - s) * n) :
    ∃ u : ℚˣ, (u : ℚ) = x - ((r : ℚ) - s) * n ∧ evalPosMHom r s n (@WeierstrassCurve.Affine.μ ℚ _
      (curve r s n).toAffine _ instDecidableEqRat (isElliptic_curve hrs hn)
      (Multiplicative.ofAdd (.some x y hns))) = QuotientGroup.mk u := by
  have : (curve r s n).IsElliptic := isElliptic_curve hrs hn
  rw [evalPosMHom_apply, evalRootMHom_mu_of_ne (eval_f_curve_pos r s n) hns hx]
  exact ⟨_, rfl, rfl⟩
private lemma evalZeroMHom_mu_torsionOrigin {r : ℕ} {s : ℤ} {n : ℕ}
    (hrs : IsRationalCosine r s) (hn : 0 < n) :
    ∃ u : ℚˣ, (u : ℚ) = -(((r : ℚ) ^ 2 - s ^ 2) * (n : ℚ) ^ 2) ∧ evalZeroMHom r s n
      (@WeierstrassCurve.Affine.μ ℚ _ (curve r s n).toAffine _ instDecidableEqRat
        (isElliptic_curve hrs hn) (Multiplicative.ofAdd (torsionOrigin hrs hn))) =
      QuotientGroup.mk u := by
  have : (curve r s n).IsElliptic := isElliptic_curve hrs hn
  have htor : torsionOrigin hrs hn = .some 0 0 (nonsingular_curve_of_equation hrs hn (by ring)) :=
    rfl
  rw [htor, evalZeroMHom_apply, evalRootMHom_mu_self]; exact ⟨_, by simp [curve_a₂, curve_a₄], rfl⟩
private lemma evalPosMHom_mu_torsionOrigin {r : ℕ} {s : ℤ} {n : ℕ}
    (hrs : IsRationalCosine r s) (hn : 0 < n) :
    ∃ u : ℚˣ, (u : ℚ) = -(((r : ℚ) - s) * n) ∧ evalPosMHom r s n (@WeierstrassCurve.Affine.μ ℚ _
      (curve r s n).toAffine _ instDecidableEqRat (isElliptic_curve hrs hn)
      (Multiplicative.ofAdd (torsionOrigin hrs hn))) = QuotientGroup.mk u := by
  have htor : torsionOrigin hrs hn = .some 0 0 (nonsingular_curve_of_equation hrs hn (by ring)) :=
    rfl
  obtain ⟨u, hu, hev⟩ := htor ▸ evalPosMHom_mu_some_of_ne hrs hn _ (curve_pos_root_pos hrs hn).ne
  exact ⟨u, by simpa using hu, hev⟩
private lemma evalZeroMHom_mu_torsionPos {r : ℕ} {s : ℤ} {n : ℕ}
    (hrs : IsRationalCosine r s) (hn : 0 < n) :
    ∃ u : ℚˣ, (u : ℚ) = ((r : ℚ) - s) * n ∧ evalZeroMHom r s n (@WeierstrassCurve.Affine.μ ℚ _
      (curve r s n).toAffine _ instDecidableEqRat (isElliptic_curve hrs hn)
      (Multiplicative.ofAdd (torsionPos hrs hn))) = QuotientGroup.mk u := by
  have htor : torsionPos hrs hn =
      .some (((r : ℚ) - s) * n) 0 (nonsingular_curve_of_equation hrs hn (by ring)) := rfl
  exact htor ▸ evalZeroMHom_mu_some_of_ne hrs hn _ (curve_pos_root_pos hrs hn).ne'
private lemma evalPosMHom_mu_torsionPos {r : ℕ} {s : ℤ} {n : ℕ}
    (hrs : IsRationalCosine r s) (hn : 0 < n) :
    ∃ u : ℚˣ, (u : ℚ) = 2 * r * ((r : ℚ) - s) * (n : ℚ) ^ 2 ∧ evalPosMHom r s n
      (@WeierstrassCurve.Affine.μ ℚ _ (curve r s n).toAffine _ instDecidableEqRat
        (isElliptic_curve hrs hn) (Multiplicative.ofAdd (torsionPos hrs hn))) =
      QuotientGroup.mk u := by
  have : (curve r s n).IsElliptic := isElliptic_curve hrs hn
  have htor : torsionPos hrs hn =
      .some (((r : ℚ) - s) * n) 0 (nonsingular_curve_of_equation hrs hn (by ring)) := rfl
  rw [htor, evalPosMHom_apply, evalRootMHom_mu_self]
  exact ⟨_, by simp only [Units.val_mk0, curve_a₂, curve_a₄]; ring, rfl⟩

/-- `zeroSignChar` evaluates to `1` on `torsionOrigin`. -/
theorem toAdd_zeroSignChar_mu_torsionOrigin {r : ℕ} {s : ℤ} {n : ℕ}
    (hrs : IsRationalCosine r s) (hn : 0 < n) :
    Multiplicative.toAdd (zeroSignChar r s n (@WeierstrassCurve.Affine.μ ℚ _
      (curve r s n).toAffine _ instDecidableEqRat (isElliptic_curve hrs hn)
      (Multiplicative.ofAdd (torsionOrigin hrs hn)))) = 1 := by
  obtain ⟨u, hu, hev⟩ := evalZeroMHom_mu_torsionOrigin hrs hn
  have hneg : (u : ℚ) < 0 := by
    rw [hu]; exact neg_lt_zero.mpr (mul_pos hrs.r_sq_sub_s_sq_rat_pos (by positivity))
  rw [zeroSignChar_apply, hev, toAdd_ratSignChar_mk]; simp [hneg]
/-- `posSignChar` evaluates to `1` on `torsionOrigin`. -/
theorem toAdd_posSignChar_mu_torsionOrigin {r : ℕ} {s : ℤ} {n : ℕ}
    (hrs : IsRationalCosine r s) (hn : 0 < n) :
    Multiplicative.toAdd (posSignChar r s n (@WeierstrassCurve.Affine.μ ℚ _
      (curve r s n).toAffine _ instDecidableEqRat (isElliptic_curve hrs hn)
      (Multiplicative.ofAdd (torsionOrigin hrs hn)))) = 1 := by
  obtain ⟨u, hu, hev⟩ := evalPosMHom_mu_torsionOrigin hrs hn
  have hneg : (u : ℚ) < 0 := by rw [hu]; exact neg_lt_zero.mpr (curve_pos_root_pos hrs hn)
  rw [posSignChar_apply, hev, toAdd_ratSignChar_mk]; simp [hneg]
/-- `zeroPrimeChar p` evaluates on `torsionOrigin` to the parity of $v_p(|r^2 - s^2|)$. -/
theorem toAdd_zeroPrimeChar_mu_torsionOrigin {r : ℕ} {s : ℤ} {n : ℕ} (p : ℕ) [Fact p.Prime]
    (hrs : IsRationalCosine r s) (hn : 0 < n) :
    Multiplicative.toAdd (zeroPrimeChar r s n p (@WeierstrassCurve.Affine.μ ℚ _
      (curve r s n).toAffine _ instDecidableEqRat (isElliptic_curve hrs hn)
      (Multiplicative.ofAdd (torsionOrigin hrs hn)))) =
      (padicValNat p ((r : ℤ) ^ 2 - s ^ 2).natAbs : ZMod 2) := by
  obtain ⟨u, hu, hev⟩ := evalZeroMHom_mu_torsionOrigin hrs hn
  have ha0 : -(((r : ℤ) ^ 2 - s ^ 2) * (n : ℤ) ^ 2) ≠ 0 := neg_ne_zero.mpr
    (mul_ne_zero hrs.r_sq_sub_s_sq_pos.ne' (pow_ne_zero 2 (Int.natCast_ne_zero.mpr hn.ne')))
  rw [zeroPrimeChar_apply, hev, toAdd_ratPrimeParityChar_mk_int ha0 (by rw [hu]; push_cast; ring)]
  simp only [Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
  exact zmod_two_padic_mul_sq (Int.natAbs_ne_zero.mpr hrs.r_sq_sub_s_sq_pos.ne') hn.ne'
/-- `posPrimeChar p` evaluates on `torsionOrigin` to the parity of $v_p(|r - s| \cdot n)$. -/
theorem toAdd_posPrimeChar_mu_torsionOrigin {r : ℕ} {s : ℤ} {n : ℕ} (p : ℕ) [Fact p.Prime]
    (hrs : IsRationalCosine r s) (hn : 0 < n) :
    Multiplicative.toAdd (posPrimeChar r s n p (@WeierstrassCurve.Affine.μ ℚ _
      (curve r s n).toAffine _ instDecidableEqRat (isElliptic_curve hrs hn)
      (Multiplicative.ofAdd (torsionOrigin hrs hn)))) =
      (padicValNat p (((r : ℤ) - s).natAbs * n) : ZMod 2) := by
  obtain ⟨u, hu, hev⟩ := evalPosMHom_mu_torsionOrigin hrs hn
  have ha0 : -(((r : ℤ) - s) * n) ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero hrs.r_sub_s_pos.ne' (Int.natCast_ne_zero.mpr hn.ne'))
  rw [posPrimeChar_apply, hev, toAdd_ratPrimeParityChar_mk_int ha0 (by rw [hu]; push_cast; ring)]
  simp [Int.natAbs_neg, Int.natAbs_mul]
/-- `zeroSignChar` evaluates to `0` on `torsionPos`. -/
theorem toAdd_zeroSignChar_mu_torsionPos {r : ℕ} {s : ℤ} {n : ℕ}
    (hrs : IsRationalCosine r s) (hn : 0 < n) :
    Multiplicative.toAdd (zeroSignChar r s n (@WeierstrassCurve.Affine.μ ℚ _
      (curve r s n).toAffine _ instDecidableEqRat (isElliptic_curve hrs hn)
      (Multiplicative.ofAdd (torsionPos hrs hn)))) = 0 := by
  obtain ⟨u, hu, hev⟩ := evalZeroMHom_mu_torsionPos hrs hn
  have hpos : ¬ ((u : ℚ) < 0) := by rw [hu]; exact not_lt.mpr (curve_pos_root_pos hrs hn).le
  rw [zeroSignChar_apply, hev, toAdd_ratSignChar_mk]; simp [hpos]
/-- `posSignChar` evaluates to `0` on `torsionPos`. -/
theorem toAdd_posSignChar_mu_torsionPos {r : ℕ} {s : ℤ} {n : ℕ}
    (hrs : IsRationalCosine r s) (hn : 0 < n) :
    Multiplicative.toAdd (posSignChar r s n (@WeierstrassCurve.Affine.μ ℚ _
      (curve r s n).toAffine _ instDecidableEqRat (isElliptic_curve hrs hn)
      (Multiplicative.ofAdd (torsionPos hrs hn)))) = 0 := by
  obtain ⟨u, hu, hev⟩ := evalPosMHom_mu_torsionPos hrs hn
  have hr : (0 : ℚ) < r := Nat.cast_pos.mpr hrs.r_pos
  have hrs_pos : (0 : ℚ) < (r : ℚ) - s := by exact_mod_cast hrs.r_sub_s_pos
  have hpos : ¬ ((u : ℚ) < 0) := by rw [hu]; exact not_lt.mpr (by positivity)
  rw [posSignChar_apply, hev, toAdd_ratSignChar_mk]; simp [hpos]
/-- `zeroPrimeChar p` evaluates on `torsionPos` to the parity of $v_p(|r - s| \cdot n)$. -/
theorem toAdd_zeroPrimeChar_mu_torsionPos {r : ℕ} {s : ℤ} {n : ℕ} (p : ℕ) [Fact p.Prime]
    (hrs : IsRationalCosine r s) (hn : 0 < n) :
    Multiplicative.toAdd (zeroPrimeChar r s n p (@WeierstrassCurve.Affine.μ ℚ _
      (curve r s n).toAffine _ instDecidableEqRat (isElliptic_curve hrs hn)
      (Multiplicative.ofAdd (torsionPos hrs hn)))) =
      (padicValNat p (((r : ℤ) - s).natAbs * n) : ZMod 2) := by
  obtain ⟨u, hu, hev⟩ := evalZeroMHom_mu_torsionPos hrs hn
  have ha0 : ((r : ℤ) - s) * n ≠ 0 :=
    mul_ne_zero hrs.r_sub_s_pos.ne' (Int.natCast_ne_zero.mpr hn.ne')
  rw [zeroPrimeChar_apply, hev, toAdd_ratPrimeParityChar_mk_int ha0 (by rw [hu]; push_cast; ring)]
  simp [Int.natAbs_mul]
/-- `posPrimeChar p` evaluates on `torsionPos` to the parity of $v_p(2 r |r - s|)$. -/
theorem toAdd_posPrimeChar_mu_torsionPos {r : ℕ} {s : ℤ} {n : ℕ} (p : ℕ) [Fact p.Prime]
    (hrs : IsRationalCosine r s) (hn : 0 < n) :
    Multiplicative.toAdd (posPrimeChar r s n p (@WeierstrassCurve.Affine.μ ℚ _
      (curve r s n).toAffine _ instDecidableEqRat (isElliptic_curve hrs hn)
      (Multiplicative.ofAdd (torsionPos hrs hn)))) =
      (padicValNat p (2 * r * ((r : ℤ) - s).natAbs) : ZMod 2) := by
  obtain ⟨u, hu, hev⟩ := evalPosMHom_mu_torsionPos hrs hn
  have hrs0 : 2 * r * ((r : ℤ) - s).natAbs ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero hrs.r_pos.ne') (Int.natAbs_ne_zero.mpr hrs.r_sub_s_pos.ne')
  have ha0 : 2 * (r : ℤ) * ((r : ℤ) - s) * (n : ℤ) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (Int.natCast_ne_zero.mpr hrs.r_pos.ne'))
      hrs.r_sub_s_pos.ne') (pow_ne_zero 2 (Int.natCast_ne_zero.mpr hn.ne'))
  have habs : (2 * (r : ℤ) * ((r : ℤ) - s) * (n : ℤ) ^ 2).natAbs =
      (2 * r * ((r : ℤ) - s).natAbs) * n ^ 2 := by
    simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]; norm_num [mul_assoc]
  rw [posPrimeChar_apply, hev,
    toAdd_ratPrimeParityChar_mk_int ha0 (by rw [hu]; push_cast; ring), habs]
  exact zmod_two_padic_mul_sq hrs0 hn.ne'
/-- `zeroSignChar` evaluates on `.some x y hns` (with `y ≠ 0`) to `1` if `x < 0` else `0`. -/
theorem toAdd_zeroSignChar_mu_some {r : ℕ} {s : ℤ} {n : ℕ}
    (hrs : IsRationalCosine r s) (hn : 0 < n) {x y : ℚ}
    (hns : (curve r s n).toAffine.Nonsingular x y) (hy : y ≠ 0) :
    Multiplicative.toAdd (zeroSignChar r s n (@WeierstrassCurve.Affine.μ ℚ _
      (curve r s n).toAffine _ instDecidableEqRat (isElliptic_curve hrs hn)
      (Multiplicative.ofAdd (.some x y hns)))) = if x < 0 then (1 : ZMod 2) else 0 := by
  obtain ⟨u, hu, hev⟩ := evalZeroMHom_mu_some_of_ne hrs hn hns (curve_x_ne_of_y_ne_zero hns hy).1
  rw [zeroSignChar_apply, hev, toAdd_ratSignChar_mk, hu]
/-- `posSignChar` evaluates on `.some x y hns` (with `y ≠ 0`) to `1` if `x - (r - s) n < 0`
else `0`. -/
theorem toAdd_posSignChar_mu_some {r : ℕ} {s : ℤ} {n : ℕ}
    (hrs : IsRationalCosine r s) (hn : 0 < n) {x y : ℚ}
    (hns : (curve r s n).toAffine.Nonsingular x y) (hy : y ≠ 0) :
    Multiplicative.toAdd (posSignChar r s n (@WeierstrassCurve.Affine.μ ℚ _
      (curve r s n).toAffine _ instDecidableEqRat (isElliptic_curve hrs hn)
      (Multiplicative.ofAdd (.some x y hns)))) =
      if x - ((r : ℚ) - s) * n < 0 then (1 : ZMod 2) else 0 := by
  obtain ⟨u, hu, hev⟩ := evalPosMHom_mu_some_of_ne hrs hn hns (curve_x_ne_of_y_ne_zero hns hy).2
  rw [posSignChar_apply, hev, toAdd_ratSignChar_mk, hu]
/-- Fast cofactor evaluation of `zeroPrimeChar` on `.some x y hns` (`y ≠ 0`) for `x = a / b`. -/
theorem toAdd_zeroPrimeChar_mu_some_div {r : ℕ} {s : ℤ} {n : ℕ} (p : ℕ) [Fact p.Prime]
    (hrs : IsRationalCosine r s) (hn : 0 < n) {x y : ℚ}
    (hns : (curve r s n).toAffine.Nonsingular x y) (hy : y ≠ 0)
    {a b m_a m_b : ℤ} {e_a e_b : ℕ} (ha : a = (p : ℤ) ^ e_a * m_a) (hb : b = (p : ℤ) ^ e_b * m_b)
    (hma : m_a % p ≠ 0) (hmb : m_b % p ≠ 0) (hx : x = (a : ℚ) / b) :
    Multiplicative.toAdd (zeroPrimeChar r s n p (@WeierstrassCurve.Affine.μ ℚ _
      (curve r s n).toAffine _ instDecidableEqRat (isElliptic_curve hrs hn)
      (Multiplicative.ofAdd (.some x y hns)))) = ((e_a + e_b : ℕ) : ZMod 2) := by
  obtain ⟨u, hu, hev⟩ := evalZeroMHom_mu_some_of_ne hrs hn hns (curve_x_ne_of_y_ne_zero hns hy).1
  rw [zeroPrimeChar_apply, hev]; exact toAdd_ratPrimeParityChar_mk_div ha hb hma hmb (hu.trans hx)
/-- Fast cofactor evaluation of `posPrimeChar` on `.some x y hns` (`y ≠ 0`) when
`x - (r - s) n = a / b`. -/
theorem toAdd_posPrimeChar_mu_some_div {r : ℕ} {s : ℤ} {n : ℕ} (p : ℕ) [Fact p.Prime]
    (hrs : IsRationalCosine r s) (hn : 0 < n) {x y : ℚ}
    (hns : (curve r s n).toAffine.Nonsingular x y) (hy : y ≠ 0)
    {a b m_a m_b : ℤ} {e_a e_b : ℕ} (ha : a = (p : ℤ) ^ e_a * m_a) (hb : b = (p : ℤ) ^ e_b * m_b)
    (hma : m_a % p ≠ 0) (hmb : m_b % p ≠ 0) (hx : x - ((r : ℚ) - s) * n = (a : ℚ) / b) :
    Multiplicative.toAdd (posPrimeChar r s n p (@WeierstrassCurve.Affine.μ ℚ _
      (curve r s n).toAffine _ instDecidableEqRat (isElliptic_curve hrs hn)
      (Multiplicative.ofAdd (.some x y hns)))) = ((e_a + e_b : ℕ) : ZMod 2) := by
  obtain ⟨u, hu, hev⟩ := evalPosMHom_mu_some_of_ne hrs hn hns (curve_x_ne_of_y_ne_zero hns hy).2
  rw [posPrimeChar_apply, hev]; exact toAdd_ratPrimeParityChar_mk_div ha hb hma hmb (hu.trans hx)
end CurveCharacters

/-! ### Master $\mathbb{F}_2$-matrix witness theorem for rank and linear independence -/

section MatrixWitness

private lemma two_nsmul_eq_zero_combo {r : ℕ} {s : ℤ} {n : ℕ}
    (hrs : IsRationalCosine r s) (hn : 0 < n) {R : (curve r s n).toAffine.Point}
    (h2R : (2 : ℕ) • R = 0) :
    ∃ d₀ d₁ : ℤ, (d₀ = 0 ∨ d₀ = 1) ∧ (d₁ = 0 ∨ d₁ = 1) ∧
      d₀ • torsionOrigin hrs hn + d₁ • torsionPos hrs hn + R = 0 := by
  rcases (two_nsmul_eq_zero_iff hrs hn R).mp h2R with h0 | h0 | h0 | h0
  · exact ⟨0, 0, Or.inl rfl, Or.inl rfl, by simp [h0]⟩
  · exact ⟨1, 0, Or.inr rfl, Or.inl rfl, by simp [h0, ← two_nsmul, two_nsmul_torsionOrigin hrs hn]⟩
  · exact ⟨0, 1, Or.inl rfl, Or.inr rfl, by simp [h0, ← two_nsmul, two_nsmul_torsionPos hrs hn]⟩
  · refine ⟨1, 1, Or.inr rfl, Or.inr rfl, ?_⟩
    rw [one_zsmul, one_zsmul, h0, torsionOrigin_add_torsionPos hrs hn, ← two_nsmul]
    exact two_nsmul_torsionNeg hrs hn

private lemma linearIndependent_of_zmod2_eval {r : ℕ} {s : ℤ} {n : ℕ}
    (hrs : IsRationalCosine r s) (hn : 0 < n) {k : ℕ}
    (P : Fin k → (curve r s n).toAffine.Point) (Q : Fin (k + 2) → (curve r s n).toAffine.Point)
    (hQ : Q = Fin.cons (torsionOrigin hrs hn) (Fin.cons (torsionPos hrs hn) P))
    (ψM : (curve r s n).toAffine.Point → Multiplicative (Fin (k + 2) → ZMod 2))
    (hψ_zero : ψM 0 = 1) (hψ_sum : ∀ (c : Fin (k + 2) → ℤ) (i₀ : Fin (k + 2)),
      Multiplicative.toAdd (ψM (∑ i : Fin (k + 2), c i • Q i)) i₀ = (c i₀ : ZMod 2)) :
    LinearIndependent ℤ P := by
  have hQ0 : Q 0 = torsionOrigin hrs hn := by rw [hQ]; rfl
  have hQ1 : Q 1 = torsionPos hrs hn := by rw [hQ]; rfl
  have hQP : ∀ j : Fin k, Q j.succ.succ = P j := fun j ↦ by rw [hQ]; rfl
  rw [Fintype.linearIndependent_iff]
  have hdesc : ∀ N : ℕ, ∀ c : Fin k → ℤ, (∑ j : Fin k, (c j).natAbs) = N →
      (∑ j : Fin k, c j • P j = 0) → ∀ j : Fin k, c j = 0 := by
    intro N; induction N using Nat.strong_induction_on with
    | ind N ih =>
      intro c hN hsum; by_cases hN0 : N = 0
      · subst hN0
        exact fun j ↦ Int.natAbs_eq_zero.mp (Finset.sum_eq_zero_iff.mp hN j (Finset.mem_univ j))
      · let cExt : Fin (k + 2) → ℤ := Fin.cons 0 (Fin.cons 0 c)
        have hcExt_sum : (∑ i : Fin (k + 2), cExt i • Q i) = 0 := by
          rw [Fin.sum_univ_succ, Fin.sum_univ_succ]; simpa [cExt, hQP] using hsum
        have heven : ∀ j : Fin k, (2 : ℤ) ∣ c j := fun j ↦ by
          have h1 := hψ_sum cExt j.succ.succ
          rw [hcExt_sum, hψ_zero, toAdd_one, Pi.zero_apply] at h1
          exact (ZMod.intCast_zmod_eq_zero_iff_dvd (c j) 2).mp (by simpa [cExt] using h1.symm)
        let c' : Fin k → ℤ := fun j ↦ c j / 2
        have hc_eq : ∀ j : Fin k, c j = 2 * c' j := fun j ↦ (Int.mul_ediv_cancel' (heven j)).symm
        let R : (curve r s n).toAffine.Point := ∑ j : Fin k, c' j • P j
        have h2R : (2 : ℕ) • R = 0 := by
          rw [two_nsmul, ← two_zsmul]; simp only [R, Finset.smul_sum, smul_smul, ← hc_eq]
          exact hsum
        obtain ⟨d₀, d₁, hd₀, hd₁, hd_eq⟩ := two_nsmul_eq_zero_combo hrs hn h2R
        let dExt : Fin (k + 2) → ℤ := Fin.cons d₀ (Fin.cons d₁ c')
        have hdExt_sum : (∑ i : Fin (k + 2), dExt i • Q i) = 0 := by
          rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
          simpa [dExt, hQ0, hQ1, hQP, R, add_assoc] using hd_eq
        have hbit : ∀ (d : ℤ) (idx : Fin (k + 2)), (d = 0 ∨ d = 1) → dExt idx = d → d = 0 := by
          rintro d idx (rfl | rfl) hde; · rfl
          have h1 := hψ_sum dExt idx; rw [hdExt_sum, hψ_zero, toAdd_one, Pi.zero_apply] at h1
          exact absurd (by simpa [hde] using h1.symm : (1 : ZMod 2) = 0) (by decide)
        have hR0 : ∑ j : Fin k, c' j • P j = 0 := by
          simpa [R, hbit d₀ 0 hd₀ rfl, hbit d₁ 1 hd₁ rfl] using hd_eq
        let N' : ℕ := ∑ j : Fin k, (c' j).natAbs
        have hN_eq : N = 2 * N' := by
          rw [← hN, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [hc_eq j, Int.natAbs_mul]; rfl
        exact fun j ↦ by rw [hc_eq j, ih N' (by omega) c' rfl hR0 j, mul_zero]
  exact fun g hg j ↦ hdesc (∑ i, (g i).natAbs) g rfl hg j

/-- Master $2$-descent rank and $\mathbb{Z}$-linear-independence theorem: given $k$ rational
points $P_0, \dots, P_{k-1}$ on `curve r s n`, a family of $m$ characters $\varphi_l$ on the
square-class group `(curve r s n).toAffine.M`, and matrices $A \in M_{(k+2)\times m}(\mathbb{F}_2)$,
$B \in M_{m\times (k+2)}(\mathbb{F}_2)$ encoding the images of `torsionOrigin`, `torsionPos`,
and $P_0, \dots, P_{k-1}$ under $\varphi_l \circ \mu$ with $A B = I_{k+2}$ (where row
`j.succ.succ` corresponds to $P_j$), the points $P_j$ are $\mathbb{Z}$-linearly independent,
each has infinite order, and $k \le r_\theta^g(n) \le s_\theta(n)$. -/
theorem rank_and_linearIndependent_of_zmod2_matrix {r : ℕ} {s : ℤ} {n : ℕ}
    (hrs : IsRationalCosine r s) (hn : 0 < n) {k m : ℕ}
    (P : Fin k → (curve r s n).toAffine.Point)
    (φ : Fin m → ((curve r s n).toAffine.M →* Multiplicative (ZMod 2)))
    (A : Matrix (Fin (k + 2)) (Fin m) (ZMod 2)) (B : Matrix (Fin m) (Fin (k + 2)) (ZMod 2))
    (hA0 : ∀ l : Fin m, Multiplicative.toAdd (φ l (@WeierstrassCurve.Affine.μ ℚ _
      (curve r s n).toAffine _ instDecidableEqRat (isElliptic_curve hrs hn)
      (Multiplicative.ofAdd (torsionOrigin hrs hn)))) = A 0 l)
    (hA1 : ∀ l : Fin m, Multiplicative.toAdd (φ l (@WeierstrassCurve.Affine.μ ℚ _
      (curve r s n).toAffine _ instDecidableEqRat (isElliptic_curve hrs hn)
      (Multiplicative.ofAdd (torsionPos hrs hn)))) = A 1 l)
    (hAP : ∀ (j : Fin k) (l : Fin m), Multiplicative.toAdd (φ l (@WeierstrassCurve.Affine.μ ℚ _
      (curve r s n).toAffine _ instDecidableEqRat (isElliptic_curve hrs hn)
      (Multiplicative.ofAdd (P j)))) = A j.succ.succ l) (hAB : A * B = 1) :
    LinearIndependent ℤ P ∧ (∀ j : Fin k, ¬ IsOfFinAddOrder (P j)) ∧
      k ≤ mordellWeilRank r s n ∧ k ≤ selmerRank hrs hn := by
  let μ' := @WeierstrassCurve.Affine.μ ℚ _ (curve r s n).toAffine _
    instDecidableEqRat (isElliptic_curve hrs hn)
  let Q : Fin (k + 2) → (curve r s n).toAffine.Point :=
    Fin.cons (torsionOrigin hrs hn) (Fin.cons (torsionPos hrs hn) P)
  have hAQ : ∀ (i : Fin (k + 2)) (l : Fin m),
      Multiplicative.toAdd (φ l (μ' (Multiplicative.ofAdd (Q i)))) = A i l := fun i l ↦ by
    cases i using Fin.cases with
    | zero => exact hA0 l
    | succ i => cases i using Fin.cases with | zero => exact hA1 l | succ j => exact hAP j l
  let ψ : (curve r s n).toAffine.M →* Multiplicative (Fin (k + 2) → ZMod 2) :=
    { toFun := fun x ↦
        Multiplicative.ofAdd (fun i' ↦ ∑ l : Fin m, Multiplicative.toAdd (φ l x) * B l i')
      map_one' := by ext i'; simp
      map_mul' := fun x y ↦ by
        ext i'; simp only [map_mul, toAdd_mul, Pi.add_apply, add_mul, Finset.sum_add_distrib]; rfl }
  have hψQ : ∀ (i i' : Fin (k + 2)),
      Multiplicative.toAdd (ψ (μ' (Multiplicative.ofAdd (Q i)))) i' = if i = i' then 1 else 0 :=
    fun i i' ↦ by
      have hmul : (A * B) i i' = (1 : Matrix (Fin (k + 2)) (Fin (k + 2)) (ZMod 2)) i i' := by
        rw [hAB]
      rw [Matrix.mul_apply, Matrix.one_apply] at hmul; simpa [ψ, hAQ] using hmul
  have hψ_sum : ∀ (c : Fin (k + 2) → ℤ) (i₀ : Fin (k + 2)),
      Multiplicative.toAdd (ψ (μ' (Multiplicative.ofAdd (∑ i : Fin (k + 2), c i • Q i)))) i₀ =
        (c i₀ : ZMod 2) := by
    intro c i₀; rw [ofAdd_sum, map_prod, map_prod, toAdd_prod, Finset.sum_apply]
    have hterm : ∀ i : Fin (k + 2), Multiplicative.toAdd (ψ (μ' (Multiplicative.ofAdd
        (c i • Q i)))) i₀ = if i = i₀ then (c i : ZMod 2) else 0 := fun i ↦ by
      rw [ofAdd_zsmul, map_zpow, map_zpow, toAdd_zpow, Pi.smul_apply, zsmul_eq_mul, hψQ i i₀]
      split_ifs <;> simp
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hlin : LinearIndependent ℤ P := linearIndependent_of_zmod2_eval hrs hn P Q rfl
    (fun pt ↦ ψ (μ' (Multiplicative.ofAdd pt))) (by simp) hψ_sum
  have hinf : ∀ j : Fin k, ¬ IsOfFinAddOrder (P j) := fun j hj ↦ by
    obtain ⟨a, ha, haP⟩ := isOfFinAddOrder_iff_zsmul_eq_zero.mp hj
    have hsum : ∑ j' : Fin k, ((Pi.single j a : Fin k → ℤ) j') • P j' = 0 := by simp [haP]
    have hzero := (Fintype.linearIndependent_iff.mp hlin) (Pi.single j a) hsum j
    exact ha (by simpa using hzero)
  have hsurj : Function.Surjective (fun x : μ'.range ↦ ψ x.1) := fun v ↦ by
    let c : Fin (k + 2) → ℤ := fun i ↦ ((Multiplicative.toAdd v i).val : ℤ)
    refine ⟨⟨μ' (Multiplicative.ofAdd (∑ i : Fin (k + 2), c i • Q i)), ⟨_, rfl⟩⟩, ?_⟩
    apply Multiplicative.toAdd.injective; ext i₀; rw [hψ_sum c i₀]; simp [c]
  have hcard_range := card_range_μ_curve hrs hn
  have hfin : Finite μ'.range := Nat.finite_of_card_ne_zero (by rw [hcard_range]; positivity)
  have hle_card := Nat.card_le_card_of_surjective _ hsurj
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_pi, hcard_range] at hle_card
  simp only [Nat.card_eq_fintype_card, ZMod.card, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin] at hle_card
  have hk_rank : k ≤ mordellWeilRank r s n :=
    Nat.le_of_add_le_add_right ((Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hle_card)
  exact ⟨hlin, hinf, hk_rank, Nat.le_trans hk_rank (mordellWeilRank_le_selmerRank hrs hn)⟩

/-- General $2$-descent $\mathbb{Z}$-linear-independence and rank lower-bound theorem for any
elliptic Weierstrass curve $W / \mathbb{Q}$ in characteristic-$\neq 2$ normal form with full
rational $2$-torsion generated by `T₀` and `T₁`. -/
theorem rank_and_linearIndependent_of_fullTwoTorsion
    (W : WeierstrassCurve ℚ) [W.IsElliptic] [W.IsCharNeTwoNF]
    (T₀ T₁ : W.toAffine.Point)
    (h2T : ∀ R : W.toAffine.Point, (2 : ℕ) • R = 0 →
      ∃ d₀ d₁ : ℤ, (d₀ = 0 ∨ d₀ = 1) ∧ (d₁ = 0 ∨ d₁ = 1) ∧ d₀ • T₀ + d₁ • T₁ + R = 0)
    (hcard2 : Nat.card (nsmulAddMonoidHom (α := W.toAffine.Point) 2).ker = 4)
    {k m : ℕ} (P : Fin k → W.toAffine.Point)
    (φ : Fin m → (W.toAffine.M →* Multiplicative (ZMod 2)))
    (A : Matrix (Fin (k + 2)) (Fin m) (ZMod 2)) (B : Matrix (Fin m) (Fin (k + 2)) (ZMod 2))
    (hA0 : ∀ l : Fin m, Multiplicative.toAdd (φ l (@WeierstrassCurve.Affine.μ ℚ _ W.toAffine _
      instDecidableEqRat inferInstance (Multiplicative.ofAdd T₀))) = A 0 l)
    (hA1 : ∀ l : Fin m, Multiplicative.toAdd (φ l (@WeierstrassCurve.Affine.μ ℚ _ W.toAffine _
      instDecidableEqRat inferInstance (Multiplicative.ofAdd T₁))) = A 1 l)
    (hAP : ∀ (j : Fin k) (l : Fin m), Multiplicative.toAdd (φ l (@WeierstrassCurve.Affine.μ ℚ _
      W.toAffine _ instDecidableEqRat inferInstance (Multiplicative.ofAdd (P j)))) =
      A j.succ.succ l)
    (hAB : A * B = 1) :
    LinearIndependent ℤ P ∧ (∀ j : Fin k, ¬ IsOfFinAddOrder (P j)) ∧
      k ≤ Module.finrank ℤ W.toAffine.Point := by
  let μ' := @WeierstrassCurve.Affine.μ ℚ _ W.toAffine _ instDecidableEqRat inferInstance
  let Q : Fin (k + 2) → W.toAffine.Point := Fin.cons T₀ (Fin.cons T₁ P)
  have hQ0 : Q 0 = T₀ := rfl
  have hQ1 : Q 1 = T₁ := rfl
  have hQP : ∀ j : Fin k, Q j.succ.succ = P j := fun _ ↦ rfl
  have hAQ : ∀ (i : Fin (k + 2)) (l : Fin m),
      Multiplicative.toAdd (φ l (μ' (Multiplicative.ofAdd (Q i)))) = A i l := fun i l ↦ by
    cases i using Fin.cases with
    | zero => exact hA0 l
    | succ i => cases i using Fin.cases with | zero => exact hA1 l | succ j => exact hAP j l
  let ψ : W.toAffine.M →* Multiplicative (Fin (k + 2) → ZMod 2) :=
    { toFun := fun x ↦
        Multiplicative.ofAdd (fun i' ↦ ∑ l : Fin m, Multiplicative.toAdd (φ l x) * B l i')
      map_one' := by ext i'; simp
      map_mul' := fun x y ↦ by
        ext i'; simp only [map_mul, toAdd_mul, Pi.add_apply, add_mul, Finset.sum_add_distrib]; rfl }
  have hψQ : ∀ (i i' : Fin (k + 2)),
      Multiplicative.toAdd (ψ (μ' (Multiplicative.ofAdd (Q i)))) i' = if i = i' then 1 else 0 :=
    fun i i' ↦ by
      have hmul : (A * B) i i' = (1 : Matrix (Fin (k + 2)) (Fin (k + 2)) (ZMod 2)) i i' := by
        rw [hAB]
      rw [Matrix.mul_apply, Matrix.one_apply] at hmul; simpa [ψ, hAQ] using hmul
  have hψ_sum : ∀ (c : Fin (k + 2) → ℤ) (i₀ : Fin (k + 2)),
      Multiplicative.toAdd (ψ (μ' (Multiplicative.ofAdd (∑ i : Fin (k + 2), c i • Q i)))) i₀ =
        (c i₀ : ZMod 2) := by
    intro c i₀; rw [ofAdd_sum, map_prod, map_prod, toAdd_prod, Finset.sum_apply]
    have hterm : ∀ i : Fin (k + 2), Multiplicative.toAdd (ψ (μ' (Multiplicative.ofAdd
        (c i • Q i)))) i₀ = if i = i₀ then (c i : ZMod 2) else 0 := fun i ↦ by
      rw [ofAdd_zsmul, map_zpow, map_zpow, toAdd_zpow, Pi.smul_apply, zsmul_eq_mul, hψQ i i₀]
      split_ifs <;> simp
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hlin : LinearIndependent ℤ P := by
    rw [Fintype.linearIndependent_iff]
    have hdesc : ∀ N : ℕ, ∀ c : Fin k → ℤ, (∑ j : Fin k, (c j).natAbs) = N →
        (∑ j : Fin k, c j • P j = 0) → ∀ j : Fin k, c j = 0 := by
      intro N; induction N using Nat.strong_induction_on with
      | ind N ih =>
        intro c hN hsum; by_cases hN0 : N = 0
        · subst hN0
          exact fun j ↦ Int.natAbs_eq_zero.mp (Finset.sum_eq_zero_iff.mp hN j (Finset.mem_univ j))
        · let cExt : Fin (k + 2) → ℤ := Fin.cons 0 (Fin.cons 0 c)
          have hcExt_sum : (∑ i : Fin (k + 2), cExt i • Q i) = 0 := by
            rw [Fin.sum_univ_succ, Fin.sum_univ_succ]; simpa [cExt, hQP] using hsum
          have heven : ∀ j : Fin k, (2 : ℤ) ∣ c j := fun j ↦ by
            have h1 := hψ_sum cExt j.succ.succ
            rw [hcExt_sum] at h1
            have h0 : Multiplicative.toAdd (ψ (μ' (Multiplicative.ofAdd (0 : W.toAffine.Point))))
                j.succ.succ = 0 := by simp
            rw [h0] at h1
            exact (ZMod.intCast_zmod_eq_zero_iff_dvd (c j) 2).mp (by simpa [cExt] using h1.symm)
          let c' : Fin k → ℤ := fun j ↦ c j / 2
          have hc_eq : ∀ j : Fin k, c j = 2 * c' j := fun j ↦ (Int.mul_ediv_cancel' (heven j)).symm
          let R : W.toAffine.Point := ∑ j : Fin k, c' j • P j
          have h2R : (2 : ℕ) • R = 0 := by
            rw [two_nsmul, ← two_zsmul]; simp only [R, Finset.smul_sum, smul_smul, ← hc_eq]
            exact hsum
          obtain ⟨d₀, d₁, hd₀, hd₁, hd_eq⟩ := h2T R h2R
          let dExt : Fin (k + 2) → ℤ := Fin.cons d₀ (Fin.cons d₁ c')
          have hdExt_sum : (∑ i : Fin (k + 2), dExt i • Q i) = 0 := by
            rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
            simpa [dExt, hQ0, hQ1, hQP, R, add_assoc] using hd_eq
          have hbit : ∀ (d : ℤ) (idx : Fin (k + 2)), (d = 0 ∨ d = 1) → dExt idx = d → d = 0 := by
            rintro d idx (rfl | rfl) hde; · rfl
            have h1 := hψ_sum dExt idx; rw [hdExt_sum] at h1
            have h0 : Multiplicative.toAdd (ψ (μ' (Multiplicative.ofAdd (0 : W.toAffine.Point))))
                idx = 0 := by simp
            rw [h0] at h1
            exact absurd (by simpa [hde] using h1.symm : (1 : ZMod 2) = 0) (by decide)
          have hR0 : ∑ j : Fin k, c' j • P j = 0 := by
            simpa [R, hbit d₀ 0 hd₀ rfl, hbit d₁ 1 hd₁ rfl] using hd_eq
          let N' : ℕ := ∑ j : Fin k, (c' j).natAbs
          have hN_eq : N = 2 * N' := by
            rw [← hN, Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by rw [hc_eq j, Int.natAbs_mul]; rfl
          exact fun j ↦ by rw [hc_eq j, ih N' (by omega) c' rfl hR0 j, mul_zero]
    exact fun g hg j ↦ hdesc (∑ i, (g i).natAbs) g rfl hg j
  have hinf : ∀ j : Fin k, ¬ IsOfFinAddOrder (P j) := fun j hj ↦ by
    obtain ⟨a, ha, haP⟩ := isOfFinAddOrder_iff_zsmul_eq_zero.mp hj
    have hsum : ∑ j' : Fin k, ((Pi.single j a : Fin k → ℤ) j') • P j' = 0 := by simp [haP]
    have hzero := (Fintype.linearIndependent_iff.mp hlin) (Pi.single j a) hsum j
    exact ha (by simpa using hzero)
  have hsurj : Function.Surjective (fun x : μ'.range ↦ ψ x.1) := fun v ↦ by
    let c : Fin (k + 2) → ℤ := fun i ↦ ((Multiplicative.toAdd v i).val : ℤ)
    refine ⟨⟨μ' (Multiplicative.ofAdd (∑ i : Fin (k + 2), c i • Q i)), ⟨_, rfl⟩⟩, ?_⟩
    apply Multiplicative.toAdd.injective; ext i₀; rw [hψ_sum c i₀]; simp [c]
  have hcard_range : Nat.card μ'.range = 2 ^ (Module.finrank ℤ W.toAffine.Point + 2) := by
    have haux : ∀ [inst : DecidableEq ℚ],
        Nat.card (@WeierstrassCurve.Affine.μ ℚ _ W.toAffine _ inst inferInstance).range =
          2 ^ (Module.finrank ℤ W.toAffine.Point + 2) := by
      intro inst
      have hcard2_inst : Nat.card (@nsmulAddMonoidHom W.toAffine.Point
          (@AddCommGroup.toAddCommMonoid _ (@WeierstrassCurve.Affine.Point.instAddCommGroup ℚ _
            W.toAffine inst)) 2).ker = 4 := by
        obtain rfl : inst = instDecidableEqRat := Subsingleton.elim _ _
        exact hcard2
      have hfin_inst : @Module.finrank ℤ W.toAffine.Point _
          (@AddCommGroup.toAddCommMonoid _ (@WeierstrassCurve.Affine.Point.instAddCommGroup ℚ _
            W.toAffine inst)) _ = Module.finrank ℤ W.toAffine.Point := by
        obtain rfl : inst = instDecidableEqRat := Subsingleton.elim _ _
        rfl
      obtain rfl : inst = fun a b ↦ Classical.propDecidable (a = b) := Subsingleton.elim _ _
      have hfg : @AddGroup.FG W.toAffine.Point
          (@AddCommGroup.toAddGroup _ (@WeierstrassCurve.Affine.Point.instAddCommGroup ℚ _
            W.toAffine (fun a b ↦ Classical.propDecidable (a = b)))) :=
        @WeierstrassCurve.Affine.fg_point_of_numberField ℚ _ _
          (fun a b ↦ Classical.propDecidable (a = b)) W.toAffine inferInstance
      have h := @WeierstrassCurve.Affine.card_range_μ ℚ _ W.toAffine inferInstance _ hfg
      rw [hcard2_inst, hfin_inst] at h
      rw [h, show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_add]
    exact haux (inst := instDecidableEqRat)
  have hfin : Finite μ'.range := Nat.finite_of_card_ne_zero (by rw [hcard_range]; positivity)
  have hle_card := Nat.card_le_card_of_surjective _ hsurj
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_pi, hcard_range] at hle_card
  simp only [Nat.card_eq_fintype_card, ZMod.card, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin] at hle_card
  exact ⟨hlin, hinf,
    Nat.le_of_add_le_add_right ((Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hle_card)⟩

end MatrixWitness

end Papers.arxiv_1102_4291

end
