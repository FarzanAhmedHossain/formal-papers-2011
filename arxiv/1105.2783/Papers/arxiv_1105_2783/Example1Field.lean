module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuhua Sun, Hui Li, Zilong Wang, Tongjiang
   Yan, "$p$-ary sequences with six-valued cross-correlation function: a new decimation of Niho
   type", arXiv:1105.2783 (v1), https://arxiv.org/abs/1105.2783. Original paper copyright (c)
   2011 the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.RingTheory.AdjoinRoot
public import Papers.arxiv_1105_2783.SixValuedNiho

/-!
# Field Construction and Primitive Element for Example 1

This module constructs the finite field $\mathrm{GF}(3^6) = \mathrm{GF}(3)[x]/(x^6 + x^5 + 2)$
from Example 1 (`main.tex:347`), proves that $f(x) = x^6 + x^5 + 2$ is irreducible over
$\mathrm{GF}(3)$ (`example1Poly_irreducible`) and that its root $\alpha$ is a primitive element of
multiplicative order $3^6 - 1 = 728$ (`example1Alpha_isPrimitiveRoot`), and establishes the
initial trace values (`mSequence_example1_init`) and LFSR recurrence
(`mSequence_example1_recurrence`) of the ternary $m$-sequence $s(t) = \mathrm{Tr}(\alpha^t)$
(used to verify `lookupTrace` via `mSequence_example1_eq_lookupTrace` in
`Papers.arxiv_1105_2783.Example1Orbits`).

## Source correspondence

- `main.tex`, Example 1 (`line 347`).

## Formalization notes

None.
-/

@[expose] public section

open Finset Polynomial

namespace Papers.arxiv_1105_2783

/-- The polynomial $f(x) = x^6 + x^5 + 2 \in \mathrm{GF}(3)[x]$ from Example 1 (`main.tex:347`). -/
noncomputable def example1Poly : (ZMod 3)[X] :=
  X ^ 6 + X ^ 5 + 2

private noncomputable def listToPoly : List (ZMod 3) → (ZMod 3)[X]
  | [] => 0
  | c :: cs => C c + X * listToPoly cs

private def listPolyScale (a : ZMod 3) (cs : List (ZMod 3)) : List (ZMod 3) :=
  cs.map (fun c ↦ a * c)

private def listPolyAdd : List (ZMod 3) → List (ZMod 3) → List (ZMod 3)
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: listPolyAdd xs ys

private def listPolyMul : List (ZMod 3) → List (ZMod 3) → List (ZMod 3)
  | [], _ => []
  | c :: cs, ys => listPolyAdd (listPolyScale c ys) (0 :: listPolyMul cs ys)

private lemma listToPoly_scale (a : ZMod 3) (cs : List (ZMod 3)) :
    listToPoly (listPolyScale a cs) = C a * listToPoly cs := by
  induction cs with
  | nil => simp [listPolyScale, listToPoly]
  | cons c cs ih =>
    change listToPoly ((a * c) :: listPolyScale a cs) = C a * (C c + X * listToPoly cs)
    dsimp [listToPoly]
    rw [map_mul, ih]
    ring

private lemma listToPoly_add (xs ys : List (ZMod 3)) :
    listToPoly (listPolyAdd xs ys) = listToPoly xs + listToPoly ys := by
  induction xs generalizing ys with
  | nil => simp [listPolyAdd, listToPoly]
  | cons x xs ih =>
    cases ys with
    | nil => simp [listPolyAdd, listToPoly]
    | cons y ys =>
      simp only [listPolyAdd, listToPoly, map_add, ih]
      ring

private lemma listToPoly_mul (xs ys : List (ZMod 3)) :
    listToPoly (listPolyMul xs ys) = listToPoly xs * listToPoly ys := by
  induction xs with
  | nil => simp [listPolyMul, listToPoly]
  | cons c cs ih =>
    simp only [listPolyMul, listToPoly_add, listToPoly_scale, listToPoly, map_zero, zero_add, ih]
    ring

private lemma coeff_listToPoly (cs : List (ZMod 3)) (k : ℕ) :
    (listToPoly cs).coeff k = cs.getD k 0 := by
  induction cs generalizing k with
  | nil => simp [listToPoly]
  | cons c cs ih =>
    cases k with
    | zero => simp [listToPoly]
    | succ k => simp [listToPoly, ih]

private lemma coeff_listToPoly_append_one (cs : List (ZMod 3)) (k : ℕ) :
    (listToPoly (cs ++ [1])).coeff k =
      if k < cs.length then cs.getD k 0 else if k = cs.length then 1 else 0 := by
  induction cs generalizing k with
  | nil =>
    cases k with
    | zero => simp [listToPoly]
    | succ k => simp [listToPoly, coeff_one]
  | cons c cs ih =>
    cases k with
    | zero => simp [listToPoly]
    | succ k =>
      simp only [List.cons_append, listToPoly, coeff_add, coeff_C, Nat.add_eq_zero_iff,
        one_ne_zero, and_false, ↓reduceIte, coeff_X_mul, zero_add, List.length_cons,
        Nat.add_lt_add_iff_right, Nat.add_right_cancel_iff, List.getD_cons_succ]
      exact ih k

private lemma monic_poly_eq_listToPoly {p : (ZMod 3)[X]} (hp : p.Monic) :
    p = listToPoly ((List.range p.natDegree).map (fun k ↦ p.coeff k) ++ [1]) := by
  ext k
  rw [coeff_listToPoly_append_one]
  simp only [List.length_map, List.length_range]
  by_cases hk : k < p.natDegree
  · simp [hk]
  · by_cases heq : k = p.natDegree
    · subst heq
      simp [hp.coeff_natDegree]
    · have hgt : p.natDegree < k := by omega
      simp [hk, heq, Polynomial.coeff_eq_zero_of_natDegree_lt hgt]

private lemma example1Poly_eq_listToPoly :
    example1Poly = listToPoly [2, 0, 0, 0, 0, 1, 1] := by
  dsimp [example1Poly, listToPoly]
  simp only [map_zero, map_one, show (C (2 : ZMod 3)) = 2 from rfl]
  ring

lemma monic_example1Poly : example1Poly.Monic ∧ example1Poly.natDegree = 6 := by
  have hdeg : (X ^ 5 + 2 : (ZMod 3)[X]).degree < 6 := by compute_degree!
  have heq : example1Poly = X ^ 6 - (-(X ^ 5 + 2)) := by dsimp [example1Poly]; ring
  have hdeg' : (-(X ^ 5 + 2) : (ZMod 3)[X]).degree < 6 := by
    rw [degree_neg]
    exact hdeg
  rw [heq]
  refine ⟨monic_X_pow_sub hdeg', ?_⟩
  compute_degree!

private lemma no_deg1_factor :
    ∀ a0 b0 b1 b2 b3 b4 : ZMod 3,
      listPolyMul [a0, 1] [b0, b1, b2, b3, b4, 1] ≠ [2, 0, 0, 0, 0, 1, 1] := by
  decide

private lemma no_deg2_factor :
    ∀ a0 a1 b0 b1 b2 b3 : ZMod 3,
      listPolyMul [a0, a1, 1] [b0, b1, b2, b3, 1] ≠ [2, 0, 0, 0, 0, 1, 1] := by
  decide

private lemma no_deg3_factor :
    ∀ a0 a1 a2 b0 b1 b2 : ZMod 3,
      listPolyMul [a0, a1, a2, 1] [b0, b1, b2, 1] ≠ [2, 0, 0, 0, 0, 1, 1] := by
  decide

private lemma listPolyScale_length (a : ZMod 3) (cs : List (ZMod 3)) :
    (listPolyScale a cs).length = cs.length :=
  List.length_map _

private lemma listPolyAdd_length (xs ys : List (ZMod 3)) :
    (listPolyAdd xs ys).length = max xs.length ys.length := by
  induction xs generalizing ys with
  | nil => simp [listPolyAdd]
  | cons x xs ih =>
    cases ys with
    | nil => simp [listPolyAdd]
    | cons y ys =>
      simp only [listPolyAdd, List.length_cons, ih]
      omega

private lemma listPolyMul_length : ∀ (xs ys : List (ZMod 3)),
    xs ≠ [] → ys ≠ [] → (listPolyMul xs ys).length = xs.length + ys.length - 1
  | [], _, hxs, _ => False.elim (hxs rfl)
  | [c], ys, _, hys => by
    have hpos : 1 ≤ ys.length := List.length_pos_of_ne_nil hys
    simp only [listPolyMul, listPolyAdd_length, listPolyScale_length, List.length_singleton]
    omega
  | c :: c' :: cs, ys, _, hys => by
    have ih := listPolyMul_length (c' :: cs) ys (List.cons_ne_nil _ _) hys
    change (listPolyAdd (listPolyScale c ys) (0 :: listPolyMul (c' :: cs) ys)).length =
      (c :: c' :: cs).length + ys.length - 1
    rw [listPolyAdd_length, listPolyScale_length, List.length_cons, ih]
    simp only [List.length_cons]
    omega

private lemma eq_of_listToPoly_eq_len7 {xs : List (ZMod 3)} (hlen : xs.length = 7)
    (heq : listToPoly xs = listToPoly [2, 0, 0, 0, 0, 1, 1]) :
    xs = [2, 0, 0, 0, 0, 1, 1] := by
  refine List.ext_getElem (by simp [hlen]) fun i hi1 hi2 ↦ ?_
  have hc := congrArg (fun p : (ZMod 3)[X] ↦ p.coeff i) heq
  rw [coeff_listToPoly, coeff_listToPoly] at hc
  have h1 : xs.getD i 0 = xs[i] := by simp [List.getD_eq_getElem?_getD, hi1]
  have h2 : ([2, 0, 0, 0, 0, 1, 1] : List (ZMod 3)).getD i 0 =
      ([2, 0, 0, 0, 0, 1, 1] : List (ZMod 3))[i] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2, Option.getD_some]
  rw [← h1, ← h2]
  exact hc

/-- The polynomial $f(x) = x^6 + x^5 + 2$ is irreducible over $\mathrm{GF}(3)$ (`main.tex:347`). -/
theorem example1Poly_irreducible : Irreducible example1Poly := by
  obtain ⟨hmon, hdeg⟩ := monic_example1Poly
  rw [irreducible_iff]
  refine ⟨fun hu ↦ ?_, fun a b hab ↦ ?_⟩
  · have := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · by_cases hua : IsUnit a
    · exact Or.inl hua
    · right
      by_contra hub
      have ha0 : a ≠ 0 := by rintro rfl; simp [hmon.ne_zero] at hab
      have hb0 : b ≠ 0 := by rintro rfl; simp [hmon.ne_zero] at hab
      have hdeg_add : a.natDegree + b.natDegree = 6 := by
        rw [← hdeg, hab, Polynomial.natDegree_mul ha0 hb0]
      have hda_pos : 1 ≤ a.natDegree := by
        by_contra h0
        exact hua (Polynomial.isUnit_iff.mpr ⟨a.coeff 0, by
          have : a.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr ha0
          simpa [Polynomial.leadingCoeff, Nat.eq_zero_of_not_pos h0] using this,
          (Polynomial.eq_C_of_natDegree_eq_zero (by omega)).symm⟩)
      have hdb_pos : 1 ≤ b.natDegree := by
        by_contra h0
        exact hub (Polynomial.isUnit_iff.mpr ⟨b.coeff 0, by
          have : b.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hb0
          simpa [Polynomial.leadingCoeff, Nat.eq_zero_of_not_pos h0] using this,
          (Polynomial.eq_C_of_natDegree_eq_zero (by omega)).symm⟩)
      suffices hcontra : ∀ (p q : (ZMod 3)[X]), p ≠ 0 → q ≠ 0 → p * q = example1Poly →
          1 ≤ p.natDegree → p.natDegree ≤ 3 → False by
        by_cases hle3 : a.natDegree ≤ 3
        · exact hcontra a b ha0 hb0 hab.symm hda_pos hle3
        · exact hcontra b a hb0 ha0 (mul_comm b a ▸ hab.symm) hdb_pos (by omega)
      intro p q hp0 hq0 hpq hdp1 hdp3
      set c := p.leadingCoeff
      have hc0 : c ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp0
      set p' := C c⁻¹ * p
      set q' := C c * q
      have hp'q' : p' * q' = example1Poly := by
        calc
          p' * q' = (C (c⁻¹ * c)) * (p * q) := by dsimp [p', q']; rw [map_mul]; ring
          _ = example1Poly := by rw [inv_mul_cancel₀ hc0, map_one, one_mul, hpq]
      have hp'_mon : p'.Monic := by
        rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
        exact inv_mul_cancel₀ hc0
      have hq'_mon : q'.Monic := by
        have hlc := congrArg Polynomial.leadingCoeff hp'q'
        rw [Polynomial.leadingCoeff_mul, hp'_mon.leadingCoeff, one_mul, hmon.leadingCoeff] at hlc
        exact hlc
      have hdp'_deg : p'.natDegree = p.natDegree := Polynomial.natDegree_C_mul (inv_ne_zero hc0)
      have hdq'_deg : q'.natDegree = q.natDegree := Polynomial.natDegree_C_mul hc0
      have hdeg'_add : p'.natDegree + q'.natDegree = 6 := by
        rw [hdp'_deg, hdq'_deg, ← hdeg, ← hpq, Polynomial.natDegree_mul hp0 hq0]
      have hp'_eq := monic_poly_eq_listToPoly hp'_mon
      have hq'_eq := monic_poly_eq_listToPoly hq'_mon
      have hprod_eq : listToPoly (listPolyMul
          ((List.range p'.natDegree).map (fun k ↦ p'.coeff k) ++ [1])
          ((List.range q'.natDegree).map (fun k ↦ q'.coeff k) ++ [1])) =
          listToPoly [2, 0, 0, 0, 0, 1, 1] := by
        rw [listToPoly_mul, ← hp'_eq, ← hq'_eq, hp'q', example1Poly_eq_listToPoly]
      have hdp'_cases : p'.natDegree = 1 ∨ p'.natDegree = 2 ∨ p'.natDegree = 3 := by omega
      rcases hdp'_cases with hd1 | hd2 | hd3
      · have hdq5 : q'.natDegree = 5 := by omega
        rw [hd1, hdq5] at hprod_eq
        simp only [List.range_succ, List.range_zero, List.map_cons, List.map_nil,
          List.nil_append, List.cons_append] at hprod_eq
        exact no_deg1_factor _ _ _ _ _ _
          (eq_of_listToPoly_eq_len7
            (listPolyMul_length _ _ (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)) hprod_eq)
      · have hdq4 : q'.natDegree = 4 := by omega
        rw [hd2, hdq4] at hprod_eq
        simp only [List.range_succ, List.range_zero, List.map_cons, List.map_nil,
          List.nil_append, List.cons_append] at hprod_eq
        exact no_deg2_factor _ _ _ _ _ _
          (eq_of_listToPoly_eq_len7
            (listPolyMul_length _ _ (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)) hprod_eq)
      · have hdq3 : q'.natDegree = 3 := by omega
        rw [hd3, hdq3] at hprod_eq
        simp only [List.range_succ, List.range_zero, List.map_cons, List.map_nil,
          List.nil_append, List.cons_append] at hprod_eq
        exact no_deg3_factor _ _ _ _ _ _
          (eq_of_listToPoly_eq_len7
            (listPolyMul_length _ _ (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)) hprod_eq)

/-- The finite field $\mathrm{GF}(3^6) = \mathrm{GF}(3)[x]/(x^6 + x^5 + 2)$ of Example 1. -/
abbrev Example1Field : Type :=
  AdjoinRoot example1Poly

instance instFactIrreducibleExample1Poly : Fact (Irreducible example1Poly) :=
  ⟨example1Poly_irreducible⟩

noncomputable instance instFintypeExample1Field : Fintype Example1Field :=
  Module.fintypeOfFintype (AdjoinRoot.powerBasis (monic_example1Poly.1).ne_zero).basis

instance instCharPExample1Field : CharP Example1Field 3 :=
  charP_of_injective_algebraMap (algebraMap (ZMod 3) Example1Field).injective 3

/-- The root $\alpha$ of $f(x) = x^6 + x^5 + 2$ in `Example1Field`. -/
noncomputable def example1Alpha : Example1Field :=
  AdjoinRoot.root example1Poly

private abbrev State6 := ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3

private def initState : State6 := (1, 0, 0, 0, 0, 0)

private def stepState (s : State6) : State6 :=
  (s.2.2.2.2.2, s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1 + 2 * s.2.2.2.2.2)

private def addState (s t : State6) : State6 :=
  (s.1 + t.1, s.2.1 + t.2.1, s.2.2.1 + t.2.2.1,
   s.2.2.2.1 + t.2.2.2.1, s.2.2.2.2.1 + t.2.2.2.2.1, s.2.2.2.2.2 + t.2.2.2.2.2)

private def trTuple (s : State6) : ZMod 3 :=
  2 * s.2.1 + s.2.2.1 + 2 * s.2.2.2.1 + s.2.2.2.2.1 + 2 * s.2.2.2.2.2

private noncomputable def decodeState (s : State6) : Example1Field :=
  algebraMap (ZMod 3) Example1Field s.1 +
  algebraMap (ZMod 3) Example1Field s.2.1 * example1Alpha +
  algebraMap (ZMod 3) Example1Field s.2.2.1 * example1Alpha ^ 2 +
  algebraMap (ZMod 3) Example1Field s.2.2.2.1 * example1Alpha ^ 3 +
  algebraMap (ZMod 3) Example1Field s.2.2.2.2.1 * example1Alpha ^ 4 +
  algebraMap (ZMod 3) Example1Field s.2.2.2.2.2 * example1Alpha ^ 5

private lemma example1Alpha_pow_six :
    example1Alpha ^ 6 = algebraMap (ZMod 3) Example1Field 2 * example1Alpha ^ 5 + 1 := by
  have hroot : Polynomial.aeval example1Alpha example1Poly = 0 := by
    dsimp [example1Alpha]
    rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  dsimp [example1Poly] at hroot
  simp only [map_add, map_pow, aeval_X, map_ofNat] at hroot
  have h3 : (3 : Example1Field) = 0 := CharP.cast_eq_zero Example1Field 3
  have h2 : algebraMap (ZMod 3) Example1Field 2 = (2 : Example1Field) := map_ofNat _ 2
  rw [h2]
  linear_combination hroot - h3 * example1Alpha ^ 5 - h3

private lemma decodeState_step (s : State6) :
    decodeState (stepState s) = decodeState s * example1Alpha := by
  dsimp [decodeState, stepState]
  simp only [map_add, map_mul]
  calc
    algebraMap (ZMod 3) Example1Field s.2.2.2.2.2 +
        algebraMap (ZMod 3) Example1Field s.1 * example1Alpha +
        algebraMap (ZMod 3) Example1Field s.2.1 * example1Alpha ^ 2 +
        algebraMap (ZMod 3) Example1Field s.2.2.1 * example1Alpha ^ 3 +
        algebraMap (ZMod 3) Example1Field s.2.2.2.1 * example1Alpha ^ 4 +
        (algebraMap (ZMod 3) Example1Field s.2.2.2.2.1 +
          algebraMap (ZMod 3) Example1Field 2 * algebraMap (ZMod 3) Example1Field s.2.2.2.2.2) *
          example1Alpha ^ 5 =
      algebraMap (ZMod 3) Example1Field s.1 * example1Alpha +
        algebraMap (ZMod 3) Example1Field s.2.1 * example1Alpha ^ 2 +
        algebraMap (ZMod 3) Example1Field s.2.2.1 * example1Alpha ^ 3 +
        algebraMap (ZMod 3) Example1Field s.2.2.2.1 * example1Alpha ^ 4 +
        algebraMap (ZMod 3) Example1Field s.2.2.2.2.1 * example1Alpha ^ 5 +
        algebraMap (ZMod 3) Example1Field s.2.2.2.2.2 *
          (algebraMap (ZMod 3) Example1Field 2 * example1Alpha ^ 5 + 1) := by ring
    _ = decodeState s * example1Alpha := by
        rw [← example1Alpha_pow_six]
        dsimp [decodeState]
        ring

private lemma decodeState_iterate (t : ℕ) :
    decodeState (Nat.iterate stepState t initState) = example1Alpha ^ t := by
  induction t with
  | zero =>
    dsimp [decodeState, initState]
    simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', decodeState_step, ih, pow_succ]

private lemma decodeState_add (s t : State6) :
    decodeState (addState s t) = decodeState s + decodeState t := by
  dsimp [decodeState, addState]
  simp only [map_add]
  ring

private noncomputable def example1PowerBasis : PowerBasis (ZMod 3) Example1Field :=
  AdjoinRoot.powerBasis (monic_example1Poly.1).ne_zero

private lemma decodeState_injective : Function.Injective decodeState := by
  obtain ⟨_, hdeg⟩ := monic_example1Poly
  let pb := example1PowerBasis
  have hdim : pb.dim = 6 := by
    dsimp [pb, example1PowerBasis]
    rw [AdjoinRoot.powerBasis_dim, hdeg]
  intro s t hst
  have hlin := Fintype.linearIndependent_iff.mp pb.basis.linearIndependent
  let coeffDiff : ℕ → ZMod 3
    | 0 => s.1 - t.1
    | 1 => s.2.1 - t.2.1
    | 2 => s.2.2.1 - t.2.2.1
    | 3 => s.2.2.2.1 - t.2.2.2.1
    | 4 => s.2.2.2.2.1 - t.2.2.2.2.1
    | 5 => s.2.2.2.2.2 - t.2.2.2.2.2
    | _ => 0
  let v : Fin pb.dim → ZMod 3 := fun i ↦ coeffDiff i.1
  have hbasis_pow : ∀ i : Fin pb.dim, pb.basis i = example1Alpha ^ (i : ℕ) := by
    intro i
    rw [PowerBasis.basis_eq_pow]
    dsimp [pb, example1PowerBasis, example1Alpha]
    rw [AdjoinRoot.powerBasis_gen]
  have hsum_eq : ∑ i : Fin pb.dim, v i • pb.basis i = decodeState s - decodeState t := by
    have hreindex : ∑ i : Fin pb.dim, v i • pb.basis i =
        ∑ k ∈ Finset.range 6, coeffDiff k • example1Alpha ^ k := by
      rw [← hdim]
      refine Finset.sum_bij (fun i _ ↦ (i : ℕ)) ?_ ?_ ?_ ?_
      · intro i _
        exact Finset.mem_range.mpr i.2
      · intro i₁ _ i₂ _ heq
        exact Fin.ext heq
      · intro k hk
        rw [Finset.mem_range] at hk
        exact ⟨⟨k, hk⟩, Finset.mem_univ _, rfl⟩
      · intro i _
        rw [hbasis_pow]
    rw [hreindex]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, coeffDiff,
      Algebra.smul_def, map_sub, pow_zero, pow_one, mul_one]
    dsimp [decodeState]
    ring
  have hv0 := hlin v (hsum_eq.trans (sub_eq_zero.mpr hst))
  have hidx : ∀ (k : ℕ) (hk : k < pb.dim), coeffDiff k = 0 := fun k hk ↦ hv0 ⟨k, hk⟩
  exact Prod.ext (sub_eq_zero.mp (hidx 0 (by omega)))
    (Prod.ext (sub_eq_zero.mp (hidx 1 (by omega)))
      (Prod.ext (sub_eq_zero.mp (hidx 2 (by omega)))
        (Prod.ext (sub_eq_zero.mp (hidx 3 (by omega)))
          (Prod.ext (sub_eq_zero.mp (hidx 4 (by omega)))
            (sub_eq_zero.mp (hidx 5 (by omega)))))))

private abbrev State6Nat := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

private def fastMod3 (n : ℕ) : ℕ :=
  if n < 3 then n
  else if n < 6 then n - 3
  else if n < 9 then n - 6
  else if n < 12 then n - 9
  else if n < 15 then n - 12
  else n - 15

private lemma fastMod3_eq_mod {n : ℕ} (hn : n < 18) : fastMod3 n = n % 3 := by
  dsimp [fastMod3]
  split_ifs <;> omega

private def initStateNat : State6Nat := (1, 0, 0, 0, 0, 0)

private def stepStateNat (s : State6Nat) : State6Nat :=
  (s.2.2.2.2.2, s.1, s.2.1, s.2.2.1, s.2.2.2.1, fastMod3 (s.2.2.2.2.1 + 2 * s.2.2.2.2.2))

private def addStateNat (s t : State6Nat) : State6Nat :=
  (fastMod3 (s.1 + t.1), fastMod3 (s.2.1 + t.2.1), fastMod3 (s.2.2.1 + t.2.2.1),
   fastMod3 (s.2.2.2.1 + t.2.2.2.1), fastMod3 (s.2.2.2.2.1 + t.2.2.2.2.1),
   fastMod3 (s.2.2.2.2.2 + t.2.2.2.2.2))

private def trTupleNat (s : State6Nat) : ℕ :=
  fastMod3 (2 * s.2.1 + s.2.2.1 + 2 * s.2.2.2.1 + s.2.2.2.2.1 + 2 * s.2.2.2.2.2)

private def natToState6 (s : State6Nat) : State6 :=
  ((s.1 : ZMod 3), (s.2.1 : ZMod 3), (s.2.2.1 : ZMod 3),
   (s.2.2.2.1 : ZMod 3), (s.2.2.2.2.1 : ZMod 3), (s.2.2.2.2.2 : ZMod 3))

private def State6NatLt3 (s : State6Nat) : Prop :=
  s.1 < 3 ∧ s.2.1 < 3 ∧ s.2.2.1 < 3 ∧ s.2.2.2.1 < 3 ∧ s.2.2.2.2.1 < 3 ∧ s.2.2.2.2.2 < 3

private lemma natToState6_step {s : State6Nat} (hs : State6NatLt3 s) :
    natToState6 (stepStateNat s) = stepState (natToState6 s) := by
  dsimp [natToState6, stepStateNat, stepState, State6NatLt3] at hs ⊢
  rw [fastMod3_eq_mod (by omega)]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_mod]

private lemma iterate_stepStateNat_lt (k : ℕ) :
    State6NatLt3 (Nat.iterate stepStateNat k initStateNat) := by
  induction k with
  | zero => dsimp [State6NatLt3, initStateNat]; omega
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    dsimp [State6NatLt3, stepStateNat] at ih ⊢
    rw [fastMod3_eq_mod (by omega)]
    exact ⟨ih.2.2.2.2.2, ih.1, ih.2.1, ih.2.2.1, ih.2.2.2.1, Nat.mod_lt _ (by decide)⟩

private lemma natToState6_iterate (k : ℕ) :
    natToState6 (Nat.iterate stepStateNat k initStateNat) = Nat.iterate stepState k initState := by
  induction k with
  | zero =>
    dsimp [natToState6, initStateNat, initState]
    simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      natToState6_step (iterate_stepStateNat_lt k), ih]

private lemma natToState6_add {s t : State6Nat} (hs : State6NatLt3 s) (ht : State6NatLt3 t) :
    natToState6 (addStateNat s t) = addState (natToState6 s) (natToState6 t) := by
  dsimp [natToState6, addStateNat, addState, State6NatLt3] at hs ht ⊢
  rw [fastMod3_eq_mod (by omega), fastMod3_eq_mod (by omega), fastMod3_eq_mod (by omega),
    fastMod3_eq_mod (by omega), fastMod3_eq_mod (by omega), fastMod3_eq_mod (by omega)]
  simp only [Nat.cast_add, ZMod.natCast_mod]

private lemma trTupleNat_cast {s : State6Nat} (hs : State6NatLt3 s) :
    (trTupleNat s : ZMod 3) = trTuple (natToState6 s) := by
  dsimp [trTupleNat, trTuple, natToState6, State6NatLt3] at hs ⊢
  rw [fastMod3_eq_mod (by omega)]
  simp only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]

private def iterStep64 (s : State6Nat) : State6Nat :=
  Nat.iterate stepStateNat 64 s

private def state0 : State6Nat := (1, 0, 0, 0, 0, 0)
private def state64 : State6Nat := (0, 1, 1, 2, 2, 2)
private def state128 : State6Nat := (2, 1, 0, 0, 0, 0)
private def state192 : State6Nat := (2, 2, 0, 2, 0, 1)
private def state256 : State6Nat := (1, 1, 1, 0, 0, 0)
private def state320 : State6Nat := (2, 0, 2, 1, 2, 1)
private def state384 : State6Nat := (2, 0, 0, 1, 0, 0)
private def state448 : State6Nat := (2, 2, 1, 1, 2, 0)
private def state512 : State6Nat := (1, 2, 0, 2, 1, 0)
private def state576 : State6Nat := (1, 0, 1, 0, 2, 2)
private def state640 : State6Nat := (2, 2, 2, 1, 1, 1)
private def state704 : State6Nat := (1, 1, 2, 1, 1, 1)

private lemma state64_step : iterStep64 state0 = state64 := rfl
private lemma state128_step : iterStep64 state64 = state128 := rfl
private lemma state192_step : iterStep64 state128 = state192 := rfl
private lemma state256_step : iterStep64 state192 = state256 := rfl
private lemma state320_step : iterStep64 state256 = state320 := rfl
private lemma state384_step : iterStep64 state320 = state384 := rfl
private lemma state448_step : iterStep64 state384 = state448 := rfl
private lemma state512_step : iterStep64 state448 = state512 := rfl
private lemma state576_step : iterStep64 state512 = state576 := rfl
private lemma state640_step : iterStep64 state576 = state640 := rfl
private lemma state704_step : iterStep64 state640 = state704 := rfl

private lemma iterStep64_chain {s t : State6Nat} {b : ℕ}
    (hs : s = Nat.iterate stepStateNat b initStateNat) (hstep : iterStep64 s = t) :
    t = Nat.iterate stepStateNat (b + 64) initStateNat := by
  change s = stepStateNat^[b] initStateNat at hs
  change stepStateNat^[64] s = t at hstep
  rw [← hstep, hs, ← Function.iterate_add_apply, Nat.add_comm]

private lemma state64_eq : state64 = Nat.iterate stepStateNat 64 initStateNat :=
  iterStep64_chain rfl state64_step
private lemma state128_eq : state128 = Nat.iterate stepStateNat 128 initStateNat :=
  iterStep64_chain state64_eq state128_step
private lemma state192_eq : state192 = Nat.iterate stepStateNat 192 initStateNat :=
  iterStep64_chain state128_eq state192_step
private lemma state256_eq : state256 = Nat.iterate stepStateNat 256 initStateNat :=
  iterStep64_chain state192_eq state256_step
private lemma state320_eq : state320 = Nat.iterate stepStateNat 320 initStateNat :=
  iterStep64_chain state256_eq state320_step
private lemma state384_eq : state384 = Nat.iterate stepStateNat 384 initStateNat :=
  iterStep64_chain state320_eq state384_step
private lemma state448_eq : state448 = Nat.iterate stepStateNat 448 initStateNat :=
  iterStep64_chain state384_eq state448_step
private lemma state512_eq : state512 = Nat.iterate stepStateNat 512 initStateNat :=
  iterStep64_chain state448_eq state512_step
private lemma state576_eq : state576 = Nat.iterate stepStateNat 576 initStateNat :=
  iterStep64_chain state512_eq state576_step
private lemma state640_eq : state640 = Nat.iterate stepStateNat 640 initStateNat :=
  iterStep64_chain state576_eq state640_step
private lemma state704_eq : state704 = Nat.iterate stepStateNat 704 initStateNat :=
  iterStep64_chain state640_eq state704_step

private def fastIterState (k : ℕ) : State6Nat :=
  if k < 64 then Nat.iterate stepStateNat k state0
  else if k < 128 then Nat.iterate stepStateNat (k - 64) state64
  else if k < 192 then Nat.iterate stepStateNat (k - 128) state128
  else if k < 256 then Nat.iterate stepStateNat (k - 192) state192
  else if k < 320 then Nat.iterate stepStateNat (k - 256) state256
  else if k < 384 then Nat.iterate stepStateNat (k - 320) state320
  else if k < 448 then Nat.iterate stepStateNat (k - 384) state384
  else if k < 512 then Nat.iterate stepStateNat (k - 448) state448
  else if k < 576 then Nat.iterate stepStateNat (k - 512) state512
  else if k < 640 then Nat.iterate stepStateNat (k - 576) state576
  else if k < 704 then Nat.iterate stepStateNat (k - 640) state640
  else Nat.iterate stepStateNat (k - 704) state704

private lemma iter_from_chunk {s : State6Nat} {b k : ℕ}
    (hs : s = Nat.iterate stepStateNat b initStateNat) (hbk : b ≤ k) :
    Nat.iterate stepStateNat (k - b) s = Nat.iterate stepStateNat k initStateNat := by
  change s = stepStateNat^[b] initStateNat at hs
  rw [hs, ← Function.iterate_add_apply, Nat.sub_add_cancel hbk]

private lemma fastIterState_eq_iterate (k : ℕ) :
    fastIterState k = Nat.iterate stepStateNat k initStateNat := by
  dsimp [fastIterState]
  split
  · rfl
  · split
    · exact iter_from_chunk state64_eq (by omega)
    · split
      · exact iter_from_chunk state128_eq (by omega)
      · split
        · exact iter_from_chunk state192_eq (by omega)
        · split
          · exact iter_from_chunk state256_eq (by omega)
          · split
            · exact iter_from_chunk state320_eq (by omega)
            · split
              · exact iter_from_chunk state384_eq (by omega)
              · split
                · exact iter_from_chunk state448_eq (by omega)
                · split
                  · exact iter_from_chunk state512_eq (by omega)
                  · split
                    · exact iter_from_chunk state576_eq (by omega)
                    · split
                      · exact iter_from_chunk state640_eq (by omega)
                      · exact iter_from_chunk state704_eq (by omega)

private lemma fastIterState_lt (k : ℕ) : State6NatLt3 (fastIterState k) := by
  rw [fastIterState_eq_iterate]
  exact iterate_stepStateNat_lt k

private lemma iterStep_prim_checks :
    fastIterState 728 = initStateNat ∧
    fastIterState 364 ≠ initStateNat ∧
    fastIterState 104 ≠ initStateNat ∧
    fastIterState 56 ≠ initStateNat :=
  ⟨rfl, by decide, by decide, by decide⟩

private lemma natToState6_injective_of_lt {s t : State6Nat}
    (hs : State6NatLt3 s) (ht : State6NatLt3 t)
    (heq : natToState6 s = natToState6 t) : s = t := by
  dsimp [State6NatLt3] at hs ht
  have h1 := congrArg (fun u : State6 ↦ (u.1.val, u.2.1.val, u.2.2.1.val,
    u.2.2.2.1.val, u.2.2.2.2.1.val, u.2.2.2.2.2.val)) heq
  dsimp [natToState6] at h1
  simp only [ZMod.val_natCast, Nat.mod_eq_of_lt hs.1, Nat.mod_eq_of_lt hs.2.1,
    Nat.mod_eq_of_lt hs.2.2.1, Nat.mod_eq_of_lt hs.2.2.2.1, Nat.mod_eq_of_lt hs.2.2.2.2.1,
    Nat.mod_eq_of_lt hs.2.2.2.2.2, Nat.mod_eq_of_lt ht.1, Nat.mod_eq_of_lt ht.2.1,
    Nat.mod_eq_of_lt ht.2.2.1, Nat.mod_eq_of_lt ht.2.2.2.1, Nat.mod_eq_of_lt ht.2.2.2.2.1,
    Nat.mod_eq_of_lt ht.2.2.2.2.2, Prod.mk.injEq] at h1
  exact Prod.ext h1.1 (Prod.ext h1.2.1 (Prod.ext h1.2.2.1
    (Prod.ext h1.2.2.2.1 (Prod.ext h1.2.2.2.2.1 h1.2.2.2.2.2))))

lemma example1Alpha_pow_728 : example1Alpha ^ 728 = 1 := by
  rw [← decodeState_iterate 728, ← natToState6_iterate 728, ← fastIterState_eq_iterate 728,
    iterStep_prim_checks.1]
  exact decodeState_iterate 0

lemma example1Alpha_pow_mod_728 (m : ℕ) :
    example1Alpha ^ (m % 728) = example1Alpha ^ m := by
  calc
    example1Alpha ^ (m % 728) =
        example1Alpha ^ (m % 728) * (example1Alpha ^ 728) ^ (m / 728) := by
      rw [example1Alpha_pow_728, one_pow, mul_one]
    _ = example1Alpha ^ (m % 728 + 728 * (m / 728)) := by rw [← pow_mul, ← pow_add]
    _ = example1Alpha ^ m := by rw [Nat.mod_add_div]

private lemma example1Alpha_pow_ne_of_iter {k : ℕ} (hk : fastIterState k ≠ initStateNat) :
    example1Alpha ^ k ≠ 1 := by
  intro h1
  apply hk
  rw [fastIterState_eq_iterate]
  apply natToState6_injective_of_lt (iterate_stepStateNat_lt k) (iterate_stepStateNat_lt 0)
  rw [natToState6_iterate k, natToState6_iterate 0]
  apply decodeState_injective
  rw [decodeState_iterate k, decodeState_iterate 0, pow_zero]
  exact h1

private lemma example1Alpha_pow_364_ne : example1Alpha ^ 364 ≠ 1 :=
  example1Alpha_pow_ne_of_iter iterStep_prim_checks.2.1

private lemma example1Alpha_pow_104_ne : example1Alpha ^ 104 ≠ 1 :=
  example1Alpha_pow_ne_of_iter iterStep_prim_checks.2.2.1

private lemma example1Alpha_pow_56_ne : example1Alpha ^ 56 ≠ 1 :=
  example1Alpha_pow_ne_of_iter iterStep_prim_checks.2.2.2

private lemma finrank_example1Field : Module.finrank (ZMod 3) Example1Field = 6 := by
  rw [example1PowerBasis.finrank]
  dsimp [example1PowerBasis]
  rw [AdjoinRoot.powerBasis_dim, monic_example1Poly.2]

/-- `Example1Field` has cardinality `3 ^ (2 * 3) = 729`. -/
theorem card_example1Field : Fintype.card Example1Field = 3 ^ (2 * 3) := by
  rw [Module.card_eq_pow_finrank (K := ZMod 3) (V := Example1Field), ZMod.card,
    finrank_example1Field]

private lemma prime_dvd_728_cases {q : ℕ} (hq_prime : Nat.Prime q) (hq_dvd : q ∣ 728) :
    q = 2 ∨ q = 7 ∨ q = 13 := by
  have h728 : 728 = 2 ^ 3 * (7 * 13) := rfl
  rw [h728] at hq_dvd
  rcases hq_prime.dvd_mul.mp hq_dvd with h2 | h91
  · left
    exact ((Nat.prime_two.dvd_iff_eq hq_prime.ne_one).mp (hq_prime.dvd_of_dvd_pow h2)).symm
  · rcases hq_prime.dvd_mul.mp h91 with h7 | h13
    · right; left
      exact (((by decide : Nat.Prime 7).dvd_iff_eq hq_prime.ne_one).mp h7).symm
    · right; right
      exact (((by decide : Nat.Prime 13).dvd_iff_eq hq_prime.ne_one).mp h13).symm

/-- `example1Alpha` is a primitive element of `Example1Field` of multiplicative order
`3 ^ 6 - 1 = 728` (`main.tex:347`). -/
theorem example1Alpha_isPrimitiveRoot : IsPrimitiveRoot example1Alpha 728 := by
  rw [IsPrimitiveRoot.iff_def]
  refine ⟨example1Alpha_pow_728, fun l hl ↦ ?_⟩
  set g := Nat.gcd l 728
  have hg_dvd_l : g ∣ l := Nat.gcd_dvd_left l 728
  have hg_dvd_728 : g ∣ 728 := Nat.gcd_dvd_right l 728
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right l (by decide)
  have hg_le : g ≤ 728 := Nat.le_of_dvd (by decide) hg_dvd_728
  suffices hg_eq : g = 728 by
    rwa [← hg_eq]
  by_contra hne
  have hg_lt : g < 728 := by omega
  have hpow_g : example1Alpha ^ g = 1 :=
    pow_gcd_eq_one.mpr ⟨hl, example1Alpha_pow_728⟩
  obtain ⟨k, hk⟩ := hg_dvd_728
  have hk_gt1 : 1 < k := by
    by_contra hk1
    have hk_eq : k = 0 ∨ k = 1 := by omega
    rcases hk_eq with rfl | rfl <;> omega
  obtain ⟨q, hq_prime, hq_dvd_k⟩ := Nat.exists_prime_and_dvd (by omega : k ≠ 1)
  have hq_dvd_728 : q ∣ 728 := dvd_trans hq_dvd_k ⟨g, by rw [hk]; ring⟩
  have hq_cases := prime_dvd_728_cases hq_prime hq_dvd_728
  have hg_dvd_quot : g ∣ (728 / q) := by
    obtain ⟨r, hr⟩ := hq_dvd_k
    have h728_eq : 728 = q * (g * r) := by
      calc
        728 = g * k := hk
        _ = g * (q * r) := by rw [hr]
        _ = q * (g * r) := by ring
    rw [h728_eq, Nat.mul_div_cancel_left _ hq_prime.pos]
    exact ⟨r, rfl⟩
  have hquot_one : example1Alpha ^ (728 / q) = 1 := by
    obtain ⟨m, hm⟩ := hg_dvd_quot
    rw [hm, pow_mul, hpow_g, one_pow]
  rcases hq_cases with rfl | rfl | rfl
  · exact example1Alpha_pow_364_ne hquot_one
  · exact example1Alpha_pow_104_ne hquot_one
  · exact example1Alpha_pow_56_ne hquot_one

private def frobSumTuple (i : ℕ) : ℕ → State6Nat
  | 0 => (0, 0, 0, 0, 0, 0)
  | k + 1 => addStateNat (frobSumTuple i k) (fastIterState ((i * 3 ^ k) % 728))

private lemma frobSumTuple_lt (i k : ℕ) : State6NatLt3 (frobSumTuple i k) := by
  induction k with
  | zero => dsimp [State6NatLt3, frobSumTuple]; omega
  | succ k ih =>
    have hstep := fastIterState_lt ((i * 3 ^ k) % 728)
    dsimp [State6NatLt3, frobSumTuple, addStateNat] at ih hstep ⊢
    rw [fastMod3_eq_mod (by omega), fastMod3_eq_mod (by omega), fastMod3_eq_mod (by omega),
      fastMod3_eq_mod (by omega), fastMod3_eq_mod (by omega), fastMod3_eq_mod (by omega)]
    exact ⟨Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide),
      Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide)⟩

private lemma frobSumTuple_check :
    frobSumTuple 0 6 = (0, 0, 0, 0, 0, 0) ∧
    frobSumTuple 1 6 = (2, 0, 0, 0, 0, 0) ∧
    frobSumTuple 2 6 = (1, 0, 0, 0, 0, 0) ∧
    frobSumTuple 3 6 = (2, 0, 0, 0, 0, 0) ∧
    frobSumTuple 4 6 = (1, 0, 0, 0, 0, 0) ∧
    frobSumTuple 5 6 = (2, 0, 0, 0, 0, 0) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma decodeState_frobSumTuple (i k : ℕ) :
    decodeState (natToState6 (frobSumTuple i k)) =
      ∑ j ∈ Finset.range k, (example1Alpha ^ i) ^ (3 ^ j) := by
  induction k with
  | zero =>
    simp [frobSumTuple, natToState6, decodeState]
  | succ k ih =>
    rw [frobSumTuple, natToState6_add (frobSumTuple_lt i k) (fastIterState_lt _),
      decodeState_add, ih, Finset.sum_range_succ, fastIterState_eq_iterate,
      natToState6_iterate, decodeState_iterate, example1Alpha_pow_mod_728, pow_mul]

private lemma finrank_zmod_example1Field :
    @Module.finrank (ZMod 3) Example1Field _ _
      (@Algebra.toModule (ZMod 3) Example1Field _ _ (ZMod.algebra Example1Field 3)) = 6 := by
  have hcard := @Module.card_eq_pow_finrank (ZMod 3) Example1Field _ _
    (@Algebra.toModule (ZMod 3) Example1Field _ _ (ZMod.algebra Example1Field 3)) _ _
  rw [card_example1Field, ZMod.card] at hcard
  exact (Nat.pow_right_injective (by decide : 2 ≤ 3) hcard).symm

private lemma trace_example1Alpha_pow_of_check (k : ℕ) (t : State6Nat)
    (hchk : frobSumTuple k 6 = t)
    (hdec : decodeState (natToState6 t) =
      algebraMap (ZMod 3) Example1Field (trTuple (Nat.iterate stepState k initState))) :
    @Algebra.trace (ZMod 3) Example1Field _ _ (ZMod.algebra Example1Field 3)
      (example1Alpha ^ k) =
      trTuple (Nat.iterate stepState k initState) := by
  have hinj : Function.Injective
      (@algebraMap (ZMod 3) Example1Field _ _ (ZMod.algebra Example1Field 3)) :=
    RingHom.injective _
  apply hinj
  have htr := FiniteField.algebraMap_trace_zmod_eq_sum_pow 3 (example1Alpha ^ k)
  rw [finrank_zmod_example1Field] at htr
  have halg_eq :
      @algebraMap (ZMod 3) Example1Field _ _ (ZMod.algebra Example1Field 3) =
      algebraMap (ZMod 3) Example1Field := RingHom.ext_zmod _ _
  rw [htr, ← decodeState_frobSumTuple k 6, hchk, hdec, halg_eq]

private lemma trace_example1Alpha_pow (i : Fin 6) :
    @Algebra.trace (ZMod 3) Example1Field _ _ (ZMod.algebra Example1Field 3)
      (example1Alpha ^ (i : ℕ)) =
      trTuple (Nat.iterate stepState (i : ℕ) initState) := by
  fin_cases i
  · exact trace_example1Alpha_pow_of_check 0 _ frobSumTuple_check.1
      (by simp [natToState6, decodeState, trTuple, initState])
  · exact trace_example1Alpha_pow_of_check 1 _ frobSumTuple_check.2.1
      (by simp [natToState6, decodeState, trTuple, stepState, initState])
  · exact trace_example1Alpha_pow_of_check 2 _ frobSumTuple_check.2.2.1
      (by simp [natToState6, decodeState, trTuple, stepState, initState])
  · exact trace_example1Alpha_pow_of_check 3 _ frobSumTuple_check.2.2.2.1
      (by simp [natToState6, decodeState, trTuple, stepState, initState])
  · exact trace_example1Alpha_pow_of_check 4 _ frobSumTuple_check.2.2.2.2.1
      (by simp [natToState6, decodeState, trTuple, stepState, initState])
  · exact trace_example1Alpha_pow_of_check 5 _ frobSumTuple_check.2.2.2.2.2
      (by simp [natToState6, decodeState, trTuple, stepState, initState])

private lemma trace_zmod_of_mul (c : ZMod 3) (x : Example1Field) :
    @Algebra.trace (ZMod 3) Example1Field _ _ (ZMod.algebra Example1Field 3)
      (AdjoinRoot.of example1Poly c * x) =
      c * @Algebra.trace (ZMod 3) Example1Field _ _ (ZMod.algebra Example1Field 3) x := by
  have hc : c = 0 ∨ c = 1 ∨ c = 2 := by
    fin_cases c
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  rcases hc with rfl | rfl | rfl
  · simp
  · simp
  · have h2 : AdjoinRoot.of example1Poly 2 = (2 : Example1Field) := map_ofNat _ 2
    rw [h2, two_mul, map_add, ← two_mul]

private lemma trace_decodeState (s : State6) :
    @Algebra.trace (ZMod 3) Example1Field _ _ (ZMod.algebra Example1Field 3)
      (decodeState s) = trTuple s := by
  dsimp [decodeState]
  rw [← mul_one (AdjoinRoot.of example1Poly s.1)]
  rw [map_add, map_add, map_add, map_add, map_add,
    trace_zmod_of_mul, trace_zmod_of_mul, trace_zmod_of_mul,
    trace_zmod_of_mul, trace_zmod_of_mul, trace_zmod_of_mul]
  have h0 := trace_example1Alpha_pow 0
  have h1 := trace_example1Alpha_pow 1
  have h2 := trace_example1Alpha_pow 2
  have h3 := trace_example1Alpha_pow 3
  have h4 := trace_example1Alpha_pow 4
  have h5 := trace_example1Alpha_pow 5
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one] at h0 h1 h2
  change @Algebra.trace (ZMod 3) Example1Field _ _ (ZMod.algebra Example1Field 3)
    (example1Alpha ^ 3) = trTuple (Nat.iterate stepState 3 initState) at h3
  change @Algebra.trace (ZMod 3) Example1Field _ _ (ZMod.algebra Example1Field 3)
    (example1Alpha ^ 4) = trTuple (Nat.iterate stepState 4 initState) at h4
  change @Algebra.trace (ZMod 3) Example1Field _ _ (ZMod.algebra Example1Field 3)
    (example1Alpha ^ 5) = trTuple (Nat.iterate stepState 5 initState) at h5
  rw [h0, h1, h2, h3, h4, h5]
  dsimp [trTuple, stepState, initState]
  ring

private lemma mSequence_example1_apply_eq (t : ℕ) :
    mSequence 3 example1Alpha t =
      trTuple (Nat.iterate stepState t initState) := by
  rw [mSequence_apply, ← decodeState_iterate, trace_decodeState]

/-- Initial six values $s(0), \dots, s(5)$ of the Example 1 ternary $m$-sequence. -/
theorem mSequence_example1_init :
    mSequence 3 example1Alpha 0 = 0 ∧
    mSequence 3 example1Alpha 1 = 2 ∧
    mSequence 3 example1Alpha 2 = 1 ∧
    mSequence 3 example1Alpha 3 = 2 ∧
    mSequence 3 example1Alpha 4 = 1 ∧
    mSequence 3 example1Alpha 5 = 2 := by
  rw [mSequence_example1_apply_eq 0, mSequence_example1_apply_eq 1,
    mSequence_example1_apply_eq 2, mSequence_example1_apply_eq 3,
    mSequence_example1_apply_eq 4, mSequence_example1_apply_eq 5]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- Linear recurrence $s(t + 6) = 2 s(t + 5) + s(t)$ over $\mathrm{GF}(3)$ for the Example 1
$m$-sequence generated by $f(x) = x^6 + x^5 + 2$. -/
theorem mSequence_example1_recurrence (t : ℕ) :
    mSequence 3 example1Alpha (t + 6) =
      2 * mSequence 3 example1Alpha (t + 5) + mSequence 3 example1Alpha t := by
  rw [mSequence_apply, mSequence_apply, mSequence_apply]
  have hpow : example1Alpha ^ (t + 6) =
      2 • example1Alpha ^ (t + 5) + example1Alpha ^ t := by
    rw [pow_add, example1Alpha_pow_six]
    have h2 : algebraMap (ZMod 3) Example1Field 2 = (2 : Example1Field) := map_ofNat _ 2
    rw [h2, two_smul]
    calc
      example1Alpha ^ t * (2 * example1Alpha ^ 5 + 1) =
          example1Alpha ^ t * example1Alpha ^ 5 + example1Alpha ^ t * example1Alpha ^ 5 +
            example1Alpha ^ t := by ring
      _ = example1Alpha ^ (t + 5) + example1Alpha ^ (t + 5) + example1Alpha ^ t := by
          rw [← pow_add]
  rw [hpow, map_add, map_nsmul, two_smul, two_mul]

end Papers.arxiv_1105_2783
