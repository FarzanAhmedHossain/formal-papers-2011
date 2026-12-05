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

public import Papers.arxiv_1107_5228.Basic
public import PaperLib.Topology.Homeomorph.Conjugacy

/-!
# Non-Uniform Cellular Automata: Strict Hierarchy and Structural Reductions

This module formalizes the class inclusions, separating examples, strict hierarchy, radius-`1`
topological conjugacy, period-`1` / radius-`1` reduction, and cellular automaton subsystem
embedding from Section 3 of *Non-Uniform Cellular Automata: classes, dynamics, and decidability*
(`arXiv:1107.5228v1`) by Alberto Dennunzio, Enrico Formenti, and Julien Provillard under standard
Lean axioms.

## Main declarations

* **Padding local rules**: `padLocalRule`, `padLocalRule_radius`, `padLocalRule_apply`.
* **Inclusions and separating witnesses**: `IsCA.isDNUCA`, `IsDNUCA.isPNUCA`, `InCA.inDNUCA`,
  `InDNUCA.inPNUCA`, `InPNUCA.inRNUCA`, `InRNUCA.inNUCA`, `exSec2_1`, `exSec2_2`,
  `exSec2_3_paper`, `exSec2_3_paper_isPNUCA`, `exSec2_3_repaired`, `exSec2_4`,
  `classHierarchy_strict`, and `classHierarchy_strict_of_nontrivial`.
* **Structural reductions and embeddings**: `rnuCA_topologicallyConjugate_radiusOne_general`,
  `rnuCA_topologicallyConjugate_radiusOne`, `pnuCA_topologicallyConjugate_periodOne_radiusOne`,
  and `rnuCA_subsystem_of_CA`.

## Source correspondence

Corresponds to Section 3 (lines 480–610) of `latajou.tex`
(`arXiv:1107.5228v1`):

* Separating examples and strict hierarchy (`CA ⊊ dν-CA ⊊ pν-CA ⊊ rν-CA ⊊ ν-CA`):
  `exSec2_1`, `exSec2_2`, `exSec2_3_paper`,
  `exSec2_3_repaired`, `exSec2_4`, `classHierarchy_strict`,
  `classHierarchy_strict_of_nontrivial`.
* Radius-`1` conjugacy, period-`1` / radius-`1` reduction, and CA
  subsystem embedding: `rnuCA_topologicallyConjugate_radiusOne_general`,
  `rnuCA_topologicallyConjugate_radiusOne`, `pnuCA_topologicallyConjugate_periodOne_radiusOne`,
  `rnuCA_subsystem_of_CA`.

## Formalization Notes

In the third example of Section 3 (`latajou.tex`, lines 509–520), the
parity-alternating rule `exSec2_3_paper` (mapping `x` at site `i` to `1` if `i` is even and `0`
otherwise) is claimed to be an `rν-CA` that is not a `pν-CA`. In fact, `exSec2_3_paper` is a
`pν-CA` with structural period `p = 2` (`exSec2_3_paper_isPNUCA`). Replacing parity with the
indicator of square indices `n^2` (`exSec2_3_repaired`) yields a genuine `rν-CA` outside `pν-CA`
(`exSec2_3_repaired_isRNUCA` and `exSec2_3_repaired_not_inPNUCA`).
-/

@[expose] public section

namespace Papers.arxiv_1107_5228

universe u

/-! ### Local-rule padding, inclusions, and strict class hierarchy -/

section Hierarchy

/-- Pad a local rule `h : LocalRule A` of radius `h.radius ≤ R` to an equivalent local rule of
radius `R`. -/
def padLocalRule {A : Type*} (h : LocalRule A) (R : ℕ) (hR : h.radius ≤ R) :
    LocalRule A where
  radius := R
  rule w := h.rule fun m : Fin (2 * h.radius + 1) ↦ w ⟨(R - h.radius) + m.1, by omega⟩

/-- Radius of `padLocalRule h R hR`. -/
@[simp]
theorem padLocalRule_radius {A : Type*} (h : LocalRule A) (R : ℕ) (hR : h.radius ≤ R) :
    (padLocalRule h R hR).radius = R := rfl

private lemma padLocalRule_apply_eq {A : Type*} {h₁ h₂ : LocalRule A} {R : ℕ}
    (hR₁ : h₁.radius ≤ R) (hR₂ : h₂.radius ≤ R) (heq : h₁ = h₂)
    (w : Fin (2 * R + 1) → A) :
    (padLocalRule h₁ R hR₁).rule w = (padLocalRule h₂ R hR₂).rule w := by
  subst heq
  rfl

/-- Applying `padLocalRule h R hR` to a radius-`R` window agrees with applying `h` to the
radius-`h.radius` window at the same site. -/
theorem padLocalRule_apply {A : Type*} (h : LocalRule A) (R : ℕ) (hR : h.radius ≤ R)
    (x : ℤ → A) (i : ℤ) :
    (padLocalRule h R hR).rule (Dynamics.twoSidedWindow R x i) =
      h.rule (Dynamics.twoSidedWindow h.radius x i) := by
  simp only [padLocalRule, Dynamics.twoSidedWindow_apply]
  congr 1
  funext m
  exact congrArg x (by omega)

/-- Every cellular automaton `IsCA H` is a `dν-CA` (`IsDNUCA H`). -/
theorem IsCA.isDNUCA {A : Type*} {H : NonUniformCA A} (h : IsCA H) : IsDNUCA H := by
  obtain ⟨f, hf⟩ := h
  exact ⟨0, f, fun i _ ↦ hf i⟩

/-- Every `dν-CA` (`IsDNUCA H`) is a `pν-CA` (`IsPNUCA H`) with structural period `1`. -/
theorem IsDNUCA.isPNUCA {A : Type*} {H : NonUniformCA A} (h : IsDNUCA H) : IsPNUCA H := by
  obtain ⟨k, f, hf⟩ := h
  refine ⟨k, f.radius, 1, (fun _ ↦ f.rule), (fun _ ↦ f.rule), Nat.one_pos,
    fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · exact hf i (lt_abs.mpr (Or.inl hi))
  · exact hf i (lt_abs.mpr (Or.inr (by omega)))

/-- Every global map in `CA` lies in `dν-CA`. -/
theorem InCA.inDNUCA {A : Type*} {G : (ℤ → A) → (ℤ → A)} (h : InCA G) : InDNUCA G := by
  obtain ⟨H, hH, rfl⟩ := h
  exact ⟨H, hH.isDNUCA, rfl⟩

/-- Every global map in `dν-CA` lies in `pν-CA`. -/
theorem InDNUCA.inPNUCA {A : Type*} {G : (ℤ → A) → (ℤ → A)} (h : InDNUCA G) : InPNUCA G := by
  obtain ⟨H, hH, rfl⟩ := h
  exact ⟨H, hH.isPNUCA, rfl⟩

/-- Every global map in `pν-CA` lies in `rν-CA` (by padding local rules on `[-k, k]` to the
maximum radius). -/
theorem InPNUCA.inRNUCA {A : Type*} {G : (ℤ → A) → (ℤ → A)} (h : InPNUCA G) : InRNUCA G := by
  obtain ⟨H, ⟨k, r, p, f, g, _, hf, hg⟩, rfl⟩ := h
  let I : Finset ℤ := Finset.Icc (-(k : ℤ)) (k : ℤ)
  let R : ℕ := max r (I.sup fun i ↦ (H.localRule i).radius)
  have hRad : ∀ i : ℤ, (H.localRule i).radius ≤ R := fun i ↦ by
    by_cases hi : i ∈ I
    · exact (Finset.le_sup (f := fun j ↦ (H.localRule j).radius) hi).trans (le_max_right _ _)
    · rw [Finset.mem_Icc, not_and, not_le] at hi
      rcases lt_or_ge i (-(k : ℤ)) with hlt | hge
      · rw [hg i hlt]
        exact le_max_left _ _
      · rw [hf i (hi hge)]
        exact le_max_left _ _
  refine ⟨⟨fun i ↦ padLocalRule (H.localRule i) R (hRad i)⟩, ⟨R, fun _ ↦ rfl⟩, ?_⟩
  funext x i
  exact padLocalRule_apply (H.localRule i) R (hRad i) x i

/-- Every global map in `rν-CA` lies in `ν-CA`. -/
theorem InRNUCA.inNUCA {A : Type*} {G : (ℤ → A) → (ℤ → A)} (h : InRNUCA G) : InNUCA G := by
  obtain ⟨H, _, rfl⟩ := h
  exact ⟨H, rfl⟩

/-- First separating example in Section 3: `H(x)_0 = 1` and `H(x)_i = 0` for `i ≠ 0`. -/
def exSec2_1 : NonUniformCA (Fin 2) where
  localRule i := ⟨0, fun _ ↦ if i = 0 then 1 else 0⟩

/-- `exSec2_1` is a `dν-CA`. -/
theorem exSec2_1_isDNUCA : IsDNUCA exSec2_1 := by
  refine ⟨0, ⟨0, fun _ ↦ 0⟩, fun i hi ↦ ?_⟩
  rw [lt_abs] at hi
  have hne : i ≠ 0 := by omega
  simp [exSec2_1, hne]

/-- `exSec2_1.globalRule` does not belong to `CA`. -/
theorem exSec2_1_not_inCA : ¬ InCA exSec2_1.globalRule := by
  rintro ⟨H, ⟨f, hf⟩, hglob⟩
  let x₀ : ℤ → Fin 2 := fun _ ↦ 0
  have h0 : H.globalRule x₀ 0 = exSec2_1.globalRule x₀ 0 := congrFun (congrFun hglob x₀) 0
  have h1 : H.globalRule x₀ 1 = exSec2_1.globalRule x₀ 1 := congrFun (congrFun hglob x₀) 1
  have hwin : Dynamics.twoSidedWindow f.radius x₀ 0 = Dynamics.twoSidedWindow f.radius x₀ 1 := rfl
  have hH0 : H.globalRule x₀ 0 = f.rule (Dynamics.twoSidedWindow f.radius x₀ 0) := by
    rw [NonUniformCA.globalRule_apply, hf 0]
  have hH1 : H.globalRule x₀ 1 = f.rule (Dynamics.twoSidedWindow f.radius x₀ 1) := by
    rw [NonUniformCA.globalRule_apply, hf 1]
  have heq : H.globalRule x₀ 0 = H.globalRule x₀ 1 := by
    rw [hH0, hH1, hwin]
  rw [h0, h1] at heq
  simp [exSec2_1, NonUniformCA.globalRule_apply] at heq

/-- Second separating example in Section 3: `H(x)_i = x_{i+1}` if `i < 0`, `x_0` if `i = 0`, and
`x_{i-1}` if `i > 0`. -/
def exSec2_2 : NonUniformCA (Fin 2) where
  localRule i :=
    ⟨1, fun w ↦ if i < 0 then w 2 else if i = 0 then w 1 else w 0⟩

/-- `exSec2_2` is a `pν-CA` with structural period `1`. -/
theorem exSec2_2_isPNUCA : IsPNUCA exSec2_2 := by
  refine ⟨0, 1, 1, (fun _ w ↦ w 0), (fun _ w ↦ w 2), Nat.one_pos, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · have h1 : ¬ (i < 0) := by omega
    have h2 : i ≠ 0 := by omega
    ext
    · rfl
    · simp [exSec2_2, h1, h2]
  · have h1 : i < 0 := by omega
    ext
    · rfl
    · simp [exSec2_2, h1]

/-- `exSec2_2.globalRule` does not belong to `dν-CA`. -/
theorem exSec2_2_not_inDNUCA : ¬ InDNUCA exSec2_2.globalRule := by
  rintro ⟨H, ⟨k, f, hf⟩, hglob⟩
  let ipos : ℤ := (k : ℤ) + 1
  let ineg : ℤ := -((k : ℤ) + 1)
  let xpos : ℤ → Fin 2 := fun j ↦ if j = ipos - 1 then 1 else 0
  let xneg : ℤ → Fin 2 := fun j ↦ xpos (j - (ineg - ipos))
  have hwin : Dynamics.twoSidedWindow f.radius xpos ipos =
      Dynamics.twoSidedWindow f.radius xneg ineg := by
    funext m
    simp only [Dynamics.twoSidedWindow_apply, xneg]
    exact congrArg xpos (by omega)
  have hHpos : H.globalRule xpos ipos = f.rule (Dynamics.twoSidedWindow f.radius xpos ipos) := by
    rw [NonUniformCA.globalRule_apply, hf ipos (lt_abs.mpr (Or.inl (by omega)))]
  have hHneg : H.globalRule xneg ineg = f.rule (Dynamics.twoSidedWindow f.radius xneg ineg) := by
    rw [NonUniformCA.globalRule_apply, hf ineg (lt_abs.mpr (Or.inr (by omega)))]
  have hHeq : H.globalRule xpos ipos = H.globalRule xneg ineg := by
    rw [hHpos, hHneg, hwin]
  have hGpos : exSec2_2.globalRule xpos ipos = 1 := by
    have hlt : ¬ (ipos < 0) := by omega
    have heq0 : ipos ≠ 0 := by omega
    simp [exSec2_2, NonUniformCA.globalRule_apply, Dynamics.twoSidedWindow_apply, hlt, heq0, xpos]
  have hGneg : exSec2_2.globalRule xneg ineg = 0 := by
    have hlt : ineg < 0 := by omega
    have h2 : ineg - ((1 : ℕ) : ℤ) + ((2 : Fin (2 * 1 + 1)).1 : ℤ) = ineg + 1 := by
      change ineg - 1 + 2 = ineg + 1
      omega
    simp only [exSec2_2, NonUniformCA.globalRule_apply, Dynamics.twoSidedWindow_apply,
      ite_eq_left hlt]
    rw [h2]
    simp only [xneg, xpos]
    split_ifs with h
    · omega
    · rfl
  have h1 : H.globalRule xpos ipos = exSec2_2.globalRule xpos ipos :=
    congrFun (congrFun hglob xpos) ipos
  have h2 : H.globalRule xneg ineg = exSec2_2.globalRule xneg ineg :=
    congrFun (congrFun hglob xneg) ineg
  rw [h1, h2, hGpos, hGneg] at hHeq
  exact absurd hHeq (by decide)

/-- Third example in Section 3 of the source paper: `H(x)_i = 1` if `i` is even, `0` otherwise. -/
def exSec2_3_paper : NonUniformCA (Fin 2) where
  localRule i := ⟨0, fun _ ↦ if i % 2 = 0 then 1 else 0⟩

/-- `exSec2_3_paper` is an `rν-CA` of radius `0`. -/
theorem exSec2_3_paper_isRNUCA : IsRNUCA exSec2_3_paper :=
  ⟨0, fun _ ↦ rfl⟩

/-- Refutation of the source remark on `exSec2_3_paper`: `exSec2_3_paper` is a `pν-CA` with
structural period `p = 2`. -/
theorem exSec2_3_paper_isPNUCA : IsPNUCA exSec2_3_paper := by
  let rule2 : Fin 2 → (Fin (2 * 0 + 1) → Fin 2) → Fin 2 :=
    fun m _ ↦ if m.1 = 0 then 1 else 0
  refine ⟨0, 0, 2, rule2, rule2, by omega, fun i _ ↦ ?_, fun i _ ↦ ?_⟩ <;>
  · ext
    · rfl
    · refine heq_of_eq (funext fun _ ↦ ?_)
      by_cases hmod : i % 2 = 0
      · have h1 : intModFin i 2 (by omega) = 0 := Fin.ext (by simp [intModFin_val]; omega)
        simp [exSec2_3_paper, rule2, hmod, h1]
      · have h1 : intModFin i 2 (by omega) ≠ 0 := by
          intro h
          have hv : (intModFin i 2 (by omega)).1 = 0 := congrArg Fin.val h
          simp [intModFin_val] at hv
          omega
        simp [exSec2_3_paper, rule2, hmod, h1]

/-- Repaired third separating witness: `H(x)_i = 1` if `i = n^2` for some `n : ℕ`, `0` otherwise.
-/
noncomputable def exSec2_3_repaired : NonUniformCA (Fin 2) where
  localRule i :=
    have := Classical.propDecidable
    ⟨0, fun _ ↦ if ∃ n : ℕ, i = (n : ℤ) ^ 2 then 1 else 0⟩

/-- `exSec2_3_repaired` is an `rν-CA` of radius `0`. -/
theorem exSec2_3_repaired_isRNUCA : IsRNUCA exSec2_3_repaired :=
  ⟨0, fun _ ↦ rfl⟩

/-- `exSec2_3_repaired.globalRule` does not belong to `pν-CA`. -/
theorem exSec2_3_repaired_not_inPNUCA : ¬ InPNUCA exSec2_3_repaired.globalRule := by
  classical
  rintro ⟨H, ⟨k, r, p, f, g, hp, hf, _⟩, hglob⟩
  let x₀ : ℤ → Fin 2 := fun _ ↦ 0
  let m : ℕ := k + p + 1
  let i : ℤ := (m : ℤ) ^ 2
  have hik : (k : ℤ) < i := by
    have hm2 : 2 ≤ m := by omega
    have hi_ge : 2 * (m : ℤ) ≤ i := by
      dsimp [i]
      nlinarith
    omega
  have hipk : (k : ℤ) < i + (p : ℤ) := by omega
  have hmod : intModFin (i + (p : ℤ)) p hp = intModFin i p hp := by
    have heq : i + (p : ℤ) = 1 * (p : ℤ) + i := by ring
    rw [heq]
    exact intModFin_mul_add hp dvd_rfl 1 i
  have hwin1 : Dynamics.twoSidedWindow r x₀ i = fun _ ↦ 0 := rfl
  have hwin2 : Dynamics.twoSidedWindow r x₀ (i + (p : ℤ)) = fun _ ↦ 0 := rfl
  have hHi : H.globalRule x₀ i = f (intModFin i p hp) (fun _ ↦ 0) := by
    rw [NonUniformCA.globalRule_apply, hf i hik, hwin1]
  have hHip : H.globalRule x₀ (i + (p : ℤ)) = f (intModFin i p hp) (fun _ ↦ 0) := by
    rw [NonUniformCA.globalRule_apply, hf (i + (p : ℤ)) hipk, hmod, hwin2]
  have hGi : exSec2_3_repaired.globalRule x₀ i = 1 := by
    have hex : ∃ n : ℕ, i = (n : ℤ) ^ 2 := ⟨m, rfl⟩
    simp [exSec2_3_repaired, NonUniformCA.globalRule_apply, hex]
  have hGip : exSec2_3_repaired.globalRule x₀ (i + (p : ℤ)) = 1 := by
    have h1 : H.globalRule x₀ i = exSec2_3_repaired.globalRule x₀ i :=
      congrFun (congrFun hglob x₀) i
    have h2 : H.globalRule x₀ (i + (p : ℤ)) = exSec2_3_repaired.globalRule x₀ (i + (p : ℤ)) :=
      congrFun (congrFun hglob x₀) (i + (p : ℤ))
    rw [← h2, hHip, ← hHi, h1, hGi]
  have hexp : ∃ n : ℕ, i + (p : ℤ) = (n : ℤ) ^ 2 := by
    by_contra hno
    simp [exSec2_3_repaired, NonUniformCA.globalRule_apply, hno] at hGip
  obtain ⟨n, hn⟩ := hexp
  have hmn : m < n := by
    by_contra! hle
    have hsq : (n : ℤ) ^ 2 ≤ (m : ℤ) ^ 2 := by nlinarith
    omega
  have hn1 : (m : ℤ) + 1 ≤ (n : ℤ) := by omega
  have hsq1 : ((m : ℤ) + 1) ^ 2 ≤ (n : ℤ) ^ 2 := by nlinarith
  have hgap : 2 * (m : ℤ) + 1 ≤ (p : ℤ) := by
    dsimp [i] at hn
    nlinarith
  omega

/-- Fourth separating example in Section 3: `H(x)_i = x_0` for all `i : ℤ`. -/
def exSec2_4 : NonUniformCA (Fin 2) where
  localRule i := ⟨i.natAbs, fun w ↦ w ⟨((i.natAbs : ℤ) - i).natAbs, by omega⟩⟩

/-- `exSec2_4.globalRule` does not belong to `rν-CA`. -/
theorem exSec2_4_not_inRNUCA : ¬ InRNUCA exSec2_4.globalRule := by
  rintro ⟨H, ⟨r, hr⟩, hglob⟩
  let i : ℤ := (r : ℤ) + 1
  let x₀ : ℤ → Fin 2 := fun _ ↦ 0
  let x₁ : ℤ → Fin 2 := fun j ↦ if j = 0 then 1 else 0
  have hcongr : H.globalRule x₀ i = H.globalRule x₁ i := by
    refine H.globalRule_apply_congr fun j hj ↦ ?_
    rw [Finset.mem_Icc, hr i] at hj
    have hj0 : j ≠ 0 := by omega
    simp [x₀, x₁, hj0]
  have hG0 : exSec2_4.globalRule x₀ i = 0 := by
    simp [exSec2_4, NonUniformCA.globalRule_apply, Dynamics.twoSidedWindow_apply, x₀]
  have hG1 : exSec2_4.globalRule x₁ i = 1 := by
    simp only [exSec2_4, NonUniformCA.globalRule_apply, Dynamics.twoSidedWindow_apply]
    have hcoord : i - (i.natAbs : ℤ) + ((((i.natAbs : ℤ) - i).natAbs : ℕ) : ℤ) = 0 := by omega
    rw [hcoord]
    simp [x₁]
  have h1 : H.globalRule x₀ i = exSec2_4.globalRule x₀ i := congrFun (congrFun hglob x₀) i
  have h2 : H.globalRule x₁ i = exSec2_4.globalRule x₁ i := congrFun (congrFun hglob x₁) i
  rw [h1, h2, hG0, hG1] at hcongr
  exact absurd hcongr (by decide)

/-- Strictness of the non-uniform CA class hierarchy `CA ⊊ dν-CA ⊊ pν-CA ⊊ rν-CA ⊊ ν-CA` over
`Fin 2`. -/
theorem classHierarchy_strict :
    (∀ G : (ℤ → Fin 2) → (ℤ → Fin 2), InCA G → InDNUCA G) ∧
    (∀ G : (ℤ → Fin 2) → (ℤ → Fin 2), InDNUCA G → InPNUCA G) ∧
    (∀ G : (ℤ → Fin 2) → (ℤ → Fin 2), InPNUCA G → InRNUCA G) ∧
    (∀ G : (ℤ → Fin 2) → (ℤ → Fin 2), InRNUCA G → InNUCA G) ∧
    (∃ G : (ℤ → Fin 2) → (ℤ → Fin 2), InDNUCA G ∧ ¬ InCA G) ∧
    (∃ G : (ℤ → Fin 2) → (ℤ → Fin 2), InPNUCA G ∧ ¬ InDNUCA G) ∧
    (∃ G : (ℤ → Fin 2) → (ℤ → Fin 2), InRNUCA G ∧ ¬ InPNUCA G) ∧
    (∃ G : (ℤ → Fin 2) → (ℤ → Fin 2), InNUCA G ∧ ¬ InRNUCA G) :=
  ⟨fun _ ↦ InCA.inDNUCA,
   fun _ ↦ InDNUCA.inPNUCA,
   fun _ ↦ InPNUCA.inRNUCA,
   fun _ ↦ InRNUCA.inNUCA,
   ⟨exSec2_1.globalRule, ⟨exSec2_1, exSec2_1_isDNUCA, rfl⟩, exSec2_1_not_inCA⟩,
   ⟨exSec2_2.globalRule, ⟨exSec2_2, exSec2_2_isPNUCA, rfl⟩, exSec2_2_not_inDNUCA⟩,
   ⟨exSec2_3_repaired.globalRule, ⟨exSec2_3_repaired, exSec2_3_repaired_isRNUCA, rfl⟩,
     exSec2_3_repaired_not_inPNUCA⟩,
   ⟨exSec2_4.globalRule, ⟨exSec2_4, rfl⟩, exSec2_4_not_inRNUCA⟩⟩

private def liftLocalRule {A : Type*} (a₀ a₁ : A) (π : A → Fin 2)
    (f : LocalRule (Fin 2)) : LocalRule A where
  radius := f.radius
  rule w := if f.rule (π ∘ w) = 0 then a₀ else a₁

private def liftFin2NUCA {A : Type*} (a₀ a₁ : A) (π : A → Fin 2)
    (H₀ : NonUniformCA (Fin 2)) : NonUniformCA A where
  localRule i := liftLocalRule a₀ a₁ π (H₀.localRule i)

private lemma liftFin2NUCA_globalRule_comp {A : Type*} {a₀ a₁ : A} {π : A → Fin 2}
    (hπ₀ : π a₀ = 0) (hπ₁ : π a₁ = 1) (H₀ : NonUniformCA (Fin 2)) (x : ℤ → Fin 2) :
    π ∘ (liftFin2NUCA a₀ a₁ π H₀).globalRule (fun j ↦ if x j = 0 then a₀ else a₁) =
      H₀.globalRule x := by
  funext i
  simp only [Function.comp_apply, NonUniformCA.globalRule_apply, liftFin2NUCA, liftLocalRule]
  have hwin : π ∘ Dynamics.twoSidedWindow (H₀.localRule i).radius
      (fun j ↦ if x j = 0 then a₀ else a₁) i =
      Dynamics.twoSidedWindow (H₀.localRule i).radius x i := by
    funext m
    simp only [Function.comp_apply, Dynamics.twoSidedWindow_apply]
    rcases Fin.exists_fin_two.mp ⟨x _, rfl⟩ with hx | hx
    · rw [hx]; simp [hπ₀]
    · rw [hx]; simp [hπ₁]
  rw [hwin]
  rcases Fin.exists_fin_two.mp
    ⟨(H₀.localRule i).rule (Dynamics.twoSidedWindow (H₀.localRule i).radius x i), rfl⟩ with h | h
  · rw [h]; simp [hπ₀]
  · rw [h]; simp [hπ₁]

private def projLocalRule {A : Type*} (a₀ a₁ : A) (π : A → Fin 2)
    (f : LocalRule A) : LocalRule (Fin 2) where
  radius := f.radius
  rule w := π (f.rule fun m ↦ if w m = 0 then a₀ else a₁)

private def projNUCA {A : Type*} (a₀ a₁ : A) (π : A → Fin 2)
    (H : NonUniformCA A) : NonUniformCA (Fin 2) where
  localRule i := projLocalRule a₀ a₁ π (H.localRule i)

private lemma projNUCA_globalRule_eq {A : Type*} {a₀ a₁ : A} {π : A → Fin 2}
    (H : NonUniformCA A) (x : ℤ → Fin 2) :
    (projNUCA a₀ a₁ π H).globalRule x =
      π ∘ H.globalRule (fun j ↦ if x j = 0 then a₀ else a₁) := by
  funext i
  simp only [Function.comp_apply, NonUniformCA.globalRule_apply, projNUCA, projLocalRule]
  congr 1

/-- Strictness of the non-uniform CA class hierarchy `CA ⊊ dν-CA ⊊ pν-CA ⊊ rν-CA ⊊ ν-CA` over
any nontrivial alphabet `A`. -/
theorem classHierarchy_strict_of_nontrivial {A : Type*} [Nontrivial A] :
    (∀ G : (ℤ → A) → (ℤ → A), InCA G → InDNUCA G) ∧
    (∀ G : (ℤ → A) → (ℤ → A), InDNUCA G → InPNUCA G) ∧
    (∀ G : (ℤ → A) → (ℤ → A), InPNUCA G → InRNUCA G) ∧
    (∀ G : (ℤ → A) → (ℤ → A), InRNUCA G → InNUCA G) ∧
    (∃ G : (ℤ → A) → (ℤ → A), InDNUCA G ∧ ¬ InCA G) ∧
    (∃ G : (ℤ → A) → (ℤ → A), InPNUCA G ∧ ¬ InDNUCA G) ∧
    (∃ G : (ℤ → A) → (ℤ → A), InRNUCA G ∧ ¬ InPNUCA G) ∧
    (∃ G : (ℤ → A) → (ℤ → A), InNUCA G ∧ ¬ InRNUCA G) := by
  classical
  obtain ⟨a₀, a₁, hne⟩ := exists_pair_ne A
  let π : A → Fin 2 := fun a ↦ if a = a₀ then 0 else 1
  have hπ₀ : π a₀ = 0 := ite_eq_left rfl
  have hπ₁ : π a₁ = 1 := ite_eq_right hne.symm
  refine ⟨fun _ ↦ InCA.inDNUCA, fun _ ↦ InDNUCA.inPNUCA, fun _ ↦ InPNUCA.inRNUCA,
    fun _ ↦ InRNUCA.inNUCA, ?_, ?_, ?_, ?_⟩
  · refine ⟨(liftFin2NUCA a₀ a₁ π exSec2_1).globalRule,
      ⟨liftFin2NUCA a₀ a₁ π exSec2_1, ?_, rfl⟩, ?_⟩
    · obtain ⟨k, f, hf⟩ := exSec2_1_isDNUCA
      exact ⟨k, liftLocalRule a₀ a₁ π f, fun i hi ↦ congrArg (liftLocalRule a₀ a₁ π) (hf i hi)⟩
    · rintro ⟨H, ⟨f, hf⟩, hglob⟩
      refine exSec2_1_not_inCA ⟨projNUCA a₀ a₁ π H,
        ⟨projLocalRule a₀ a₁ π f, fun i ↦ congrArg (projLocalRule a₀ a₁ π) (hf i)⟩, ?_⟩
      funext x
      rw [projNUCA_globalRule_eq, hglob, liftFin2NUCA_globalRule_comp hπ₀ hπ₁]
  · refine ⟨(liftFin2NUCA a₀ a₁ π exSec2_2).globalRule,
      ⟨liftFin2NUCA a₀ a₁ π exSec2_2, ?_, rfl⟩, ?_⟩
    · obtain ⟨k, r, p, f, g, hp, hf, hg⟩ := exSec2_2_isPNUCA
      refine ⟨k, r, p,
        (fun m w ↦ if f m (π ∘ w) = 0 then a₀ else a₁),
        (fun m w ↦ if g m (π ∘ w) = 0 then a₀ else a₁),
        hp,
        fun i hi ↦ congrArg (liftLocalRule a₀ a₁ π) (hf i hi),
        fun i hi ↦ congrArg (liftLocalRule a₀ a₁ π) (hg i hi)⟩
    · rintro ⟨H, ⟨k, f, hf⟩, hglob⟩
      refine exSec2_2_not_inDNUCA ⟨projNUCA a₀ a₁ π H,
        ⟨k, projLocalRule a₀ a₁ π f, fun i hi ↦ congrArg (projLocalRule a₀ a₁ π) (hf i hi)⟩, ?_⟩
      funext x
      rw [projNUCA_globalRule_eq, hglob, liftFin2NUCA_globalRule_comp hπ₀ hπ₁]
  · refine ⟨(liftFin2NUCA a₀ a₁ π exSec2_3_repaired).globalRule,
      ⟨liftFin2NUCA a₀ a₁ π exSec2_3_repaired, ⟨0, fun _ ↦ rfl⟩, rfl⟩, ?_⟩
    rintro ⟨H, ⟨k, r, p, f, g, hp, hf, hg⟩, hglob⟩
    refine exSec2_3_repaired_not_inPNUCA ⟨projNUCA a₀ a₁ π H,
      ⟨k, r, p,
        (fun m w ↦ π (f m fun t ↦ if w t = 0 then a₀ else a₁)),
        (fun m w ↦ π (g m fun t ↦ if w t = 0 then a₀ else a₁)),
        hp,
        fun i hi ↦ congrArg (projLocalRule a₀ a₁ π) (hf i hi),
        fun i hi ↦ congrArg (projLocalRule a₀ a₁ π) (hg i hi)⟩, ?_⟩
    funext x
    rw [projNUCA_globalRule_eq, hglob, liftFin2NUCA_globalRule_comp hπ₀ hπ₁]
  · refine ⟨(liftFin2NUCA a₀ a₁ π exSec2_4).globalRule,
      ⟨liftFin2NUCA a₀ a₁ π exSec2_4, rfl⟩, ?_⟩
    rintro ⟨H, ⟨r, hr⟩, hglob⟩
    refine exSec2_4_not_inRNUCA ⟨projNUCA a₀ a₁ π H,
      ⟨r, fun i ↦ by simp [projNUCA, projLocalRule, hr i]⟩, ?_⟩
    funext x
    rw [projNUCA_globalRule_eq, hglob, liftFin2NUCA_globalRule_comp hπ₀ hπ₁]

end Hierarchy

/-! ### Radius-1 conjugacy, period-1 reduction, and CA subsystem embedding -/

section ReductionsAndEmbeddings

private def blockHomeomorph (A : Type u) [TopologicalSpace A] (m : ℕ) (hm : 0 < m) :
    (ℤ → A) ≃ₜ (ℤ → Fin m → A) where
  toFun x q j := x (q * (m : ℤ) + (j.1 : ℤ))
  invFun y n := y (n / (m : ℤ)) (intModFin n m hm)
  left_inv x := by
    funext n
    have hm_pos : (0 : ℤ) < (m : ℤ) := Nat.cast_pos.mpr hm
    have hrem : ((n % (m : ℤ)).natAbs : ℤ) = n % (m : ℤ) :=
      Int.natAbs_of_nonneg (Int.emod_nonneg n hm_pos.ne')
    have hdivmod : (n / (m : ℤ)) * (m : ℤ) + n % (m : ℤ) = n := by
      rw [mul_comm]
      exact Int.mul_ediv_add_emod n (m : ℤ)
    dsimp only
    rw [intModFin_val, hrem, hdivmod]
  right_inv y := by
    funext q j
    have hm_pos : (0 : ℤ) < (m : ℤ) := Nat.cast_pos.mpr hm
    have hj_nonneg : (0 : ℤ) ≤ (j.1 : ℤ) := Int.natCast_nonneg j.1
    have hj_lt : (j.1 : ℤ) < (m : ℤ) := Int.ofNat_lt.mpr j.2
    have hdiv : (q * (m : ℤ) + (j.1 : ℤ)) / (m : ℤ) = q := by
      rw [Int.mul_add_ediv_right q (j.1 : ℤ) hm_pos.ne',
        Int.ediv_eq_zero_of_lt hj_nonneg hj_lt, add_zero]
    have hmod : (q * (m : ℤ) + (j.1 : ℤ)) % (m : ℤ) = (j.1 : ℤ) := by
      have heq : q * (m : ℤ) + (j.1 : ℤ) = (j.1 : ℤ) + (m : ℤ) * q := by ring
      rw [heq, Int.add_mul_emod_self_left, Int.emod_eq_of_lt hj_nonneg hj_lt]
    dsimp only
    rw [hdiv]
    congr 1
    ext
    simp [intModFin_val, hmod]
  continuous_toFun := continuous_pi fun q ↦ continuous_pi fun j ↦
    continuous_apply (q * (m : ℤ) + (j.1 : ℤ))
  continuous_invFun := continuous_pi fun n ↦
    (continuous_apply (intModFin n m hm)).comp (continuous_apply (n / (m : ℤ)))

private def blockWindow {A : Type u} (m : ℕ) (hm : 0 < m)
    (w : Fin (2 * 1 + 1) → (Fin m → A)) (j : Fin m) : Fin (2 * m + 1) → A :=
  fun t ↦ w ⟨(j.1 + t.1) / m, Nat.div_lt_of_lt_mul (by omega)⟩
    ⟨(j.1 + t.1) % m, Nat.mod_lt _ hm⟩

private lemma blockWindow_twoSidedWindow {A : Type u} [TopologicalSpace A] (m : ℕ) (hm : 0 < m)
    (x : ℤ → A) (q : ℤ) (j : Fin m) :
    blockWindow m hm (Dynamics.twoSidedWindow 1 (blockHomeomorph A m hm x) q) j =
      Dynamics.twoSidedWindow m x (q * (m : ℤ) + (j.1 : ℤ)) := by
  funext t
  dsimp only [blockWindow, Dynamics.twoSidedWindow_apply, blockHomeomorph,
    Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk]
  have hdivmod : ((((j.1 + t.1) / m : ℕ) : ℤ) * (m : ℤ) + (((j.1 + t.1) % m : ℕ) : ℤ)) =
      (j.1 : ℤ) + (t.1 : ℤ) := by
    have hnat : ((j.1 + t.1) / m) * m + (j.1 + t.1) % m = j.1 + t.1 := by
      rw [mul_comm]
      exact Nat.div_add_mod (j.1 + t.1) m
    exact_mod_cast hnat
  refine congrArg x ?_
  have h1 : (q - ((1 : ℕ) : ℤ) + (((j.1 + t.1) / m : ℕ) : ℤ)) * (m : ℤ) +
      (((j.1 + t.1) % m : ℕ) : ℤ) =
      (q - 1) * (m : ℤ) +
        (((((j.1 + t.1) / m : ℕ) : ℤ) * (m : ℤ) + (((j.1 + t.1) % m : ℕ) : ℤ))) := by ring
  rw [h1, hdivmod]
  ring

/-- Every `rν-CA` over any topological alphabet `A` is topologically conjugate to an `rν-CA` of
uniform radius `1` over a topological alphabet `B`. -/
theorem rnuCA_topologicallyConjugate_radiusOne_general {A : Type u} [TopologicalSpace A]
    (H : NonUniformCA A) (r : ℕ) (hH : IsRNUCAWith H r) :
    ∃ (B : Type u) (_ : TopologicalSpace B) (H' : NonUniformCA B),
      IsRNUCAWith H' 1 ∧
        ∃ φ : (ℤ → A) ≃ₜ (ℤ → B), φ.IsTopologicalConjugacy H.globalRule H'.globalRule := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · refine ⟨A, inferInstance,
      ⟨fun i ↦ padLocalRule (H.localRule i) 1 (by rw [hH i]; omega)⟩,
      fun _ ↦ rfl, Homeomorph.refl (ℤ → A), fun x ↦ ?_⟩
    funext i
    exact (padLocalRule_apply (H.localRule i) 1 (by rw [hH i]; omega) x i).symm
  · refine ⟨Fin r → A, inferInstance,
      ⟨fun q ↦ ⟨1, fun w j ↦ (padLocalRule (H.localRule (q * (r : ℤ) + (j.1 : ℤ))) r
        (by rw [hH _])).rule (blockWindow r hr w j)⟩⟩,
      fun _ ↦ rfl, blockHomeomorph A r hr, fun x ↦ ?_⟩
    funext q j
    dsimp only [blockHomeomorph, Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk]
    rw [NonUniformCA.globalRule_apply]
    exact (padLocalRule_apply (H.localRule (q * (r : ℤ) + (j.1 : ℤ))) r (by rw [hH _]) x
      (q * (r : ℤ) + (j.1 : ℤ))).symm.trans
      (congrArg (padLocalRule (H.localRule (q * (r : ℤ) + (j.1 : ℤ))) r (by rw [hH _])).rule
        (blockWindow_twoSidedWindow r hr x q j).symm)

/-- Every `rν-CA` over a finite discrete alphabet `A` is topologically conjugate to an `rν-CA`
of uniform radius `1` over a finite discrete alphabet `B`. -/
theorem rnuCA_topologicallyConjugate_radiusOne {A : Type u} [Finite A] [TopologicalSpace A]
    [DiscreteTopology A] (H : NonUniformCA A) (r : ℕ) (hH : IsRNUCAWith H r) :
    ∃ (B : Type u) (_ : Fintype B) (_ : TopologicalSpace B) (_ : DiscreteTopology B)
      (H' : NonUniformCA B), IsRNUCAWith H' 1 ∧
        ∃ φ : (ℤ → A) ≃ₜ (ℤ → B), φ.IsTopologicalConjugacy H.globalRule H'.globalRule := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · refine ⟨A, Fintype.ofFinite A, inferInstance, inferInstance,
      ⟨fun i ↦ padLocalRule (H.localRule i) 1 (by rw [hH i]; omega)⟩,
      fun _ ↦ rfl, Homeomorph.refl (ℤ → A), fun x ↦ ?_⟩
    funext i
    exact (padLocalRule_apply (H.localRule i) 1 (by rw [hH i]; omega) x i).symm
  · refine ⟨Fin r → A, Fintype.ofFinite (Fin r → A), inferInstance, inferInstance,
      ⟨fun q ↦ ⟨1, fun w j ↦ (padLocalRule (H.localRule (q * (r : ℤ) + (j.1 : ℤ))) r
        (by rw [hH _])).rule (blockWindow r hr w j)⟩⟩,
      fun _ ↦ rfl, blockHomeomorph A r hr, fun x ↦ ?_⟩
    funext q j
    dsimp only [blockHomeomorph, Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk]
    rw [NonUniformCA.globalRule_apply]
    exact (padLocalRule_apply (H.localRule (q * (r : ℤ) + (j.1 : ℤ))) r (by rw [hH _]) x
      (q * (r : ℤ) + (j.1 : ℤ))).symm.trans
      (congrArg (padLocalRule (H.localRule (q * (r : ℤ) + (j.1 : ℤ))) r (by rw [hH _])).rule
        (blockWindow_twoSidedWindow r hr x q j).symm)

/-- Every `pν-CA` over a finite discrete alphabet `A` is topologically conjugate to a `pν-CA` of
structural period `1` and uniform radius `1` over a finite discrete alphabet `B` (with decidable
equality when `A` has decidable equality). -/
theorem pnuCA_topologicallyConjugate_periodOne_radiusOne {A : Type u} [Finite A]
    [TopologicalSpace A] [DiscreteTopology A] (H : NonUniformCA A) (k r p : ℕ)
    (f g : Fin p → (Fin (2 * r + 1) → A) → A) (hH : IsPNUCAWith H k r p f g) :
    ∃ (B : Type u) (_ : Fintype B) (_ : DecidableEq B) (_ : TopologicalSpace B)
      (_ : DiscreteTopology B)
      (H' : NonUniformCA B) (k' : ℕ) (f' g' : Fin 1 → (Fin (2 * 1 + 1) → B) → B),
      IsRNUCAWith H' 1 ∧ IsPNUCAWith H' k' 1 1 f' g' ∧
        ∃ φ : (ℤ → A) ≃ₜ (ℤ → B), φ.IsTopologicalConjugacy H.globalRule H'.globalRule := by
  classical
  obtain ⟨hp, hf, hg⟩ := hH
  let R₀ : ℕ := (Finset.Icc (-(k : ℤ)) (k : ℤ)).sup fun i ↦ (H.localRule i).radius
  let m : ℕ := Nat.lcm p (max 1 (max r R₀))
  have hm : 0 < m := Nat.lcm_pos hp (by omega)
  have hpm : p ∣ m := Nat.dvd_lcm_left p (max 1 (max r R₀))
  have hm_ge : max 1 (max r R₀) ≤ m := Nat.le_of_dvd hm (Nat.dvd_lcm_right p (max 1 (max r R₀)))
  have hrm : r ≤ m := by omega
  have hRad : ∀ i : ℤ, (H.localRule i).radius ≤ m := fun i ↦ by
    by_cases hi : i ∈ Finset.Icc (-(k : ℤ)) (k : ℤ)
    · have hle : (H.localRule i).radius ≤ R₀ :=
        Finset.le_sup (f := fun j ↦ (H.localRule j).radius) hi
      omega
    · rw [Finset.mem_Icc, not_and, not_le] at hi
      rcases lt_or_ge i (-(k : ℤ)) with hlt | hge
      · rw [hg i hlt]
        exact hrm
      · rw [hf i (hi hge)]
        exact hrm
  let H' : NonUniformCA (Fin m → A) :=
    ⟨fun q ↦ ⟨1, fun w j ↦
      (padLocalRule (H.localRule (q * (m : ℤ) + (j.1 : ℤ))) m (hRad _)).rule
        (blockWindow m hm w j)⟩⟩
  let f' : Fin 1 → (Fin (2 * 1 + 1) → (Fin m → A)) → (Fin m → A) :=
    fun _ w j ↦ (padLocalRule ⟨r, f (intModFin (j.1 : ℤ) p hp)⟩ m hrm).rule
      (blockWindow m hm w j)
  let g' : Fin 1 → (Fin (2 * 1 + 1) → (Fin m → A)) → (Fin m → A) :=
    fun _ w j ↦ (padLocalRule ⟨r, g (intModFin (j.1 : ℤ) p hp)⟩ m hrm).rule
      (blockWindow m hm w j)
  refine ⟨Fin m → A, Fintype.ofFinite (Fin m → A), inferInstance, inferInstance, inferInstance,
    H', k + 1, f', g', fun _ ↦ rfl, ⟨Nat.one_pos, fun q hq ↦ ?_, fun q hq ↦ ?_⟩,
    blockHomeomorph A m hm, fun x ↦ ?_⟩
  · ext
    · rfl
    · refine heq_of_eq (funext fun w ↦ funext fun j ↦ ?_)
      have hqm_gt : (k : ℤ) < q * (m : ℤ) + (j.1 : ℤ) := by
        have hq' : (k : ℤ) + 1 ≤ q := by omega
        have hm1 : (1 : ℤ) ≤ (m : ℤ) := by omega
        have hqm : (k : ℤ) + 1 ≤ q * (m : ℤ) := by nlinarith
        omega
      have hloc := hf (q * (m : ℤ) + (j.1 : ℤ)) hqm_gt
      have hmod := intModFin_mul_add hp hpm q (j.1 : ℤ)
      exact padLocalRule_apply_eq (hRad _) hrm (hloc.trans (by rw [hmod])) (blockWindow m hm w j)
  · ext
    · rfl
    · refine heq_of_eq (funext fun w ↦ funext fun j ↦ ?_)
      have hqm_lt : q * (m : ℤ) + (j.1 : ℤ) < -(k : ℤ) := by
        have hq' : q + 1 ≤ -((k : ℤ) + 1) := by omega
        have hm1 : (1 : ℤ) ≤ (m : ℤ) := by omega
        have hqm : (q + 1) * (m : ℤ) ≤ -((k : ℤ) + 1) := by nlinarith
        have hjlt : (j.1 : ℤ) < (m : ℤ) := Int.ofNat_lt.mpr j.2
        linarith
      have hloc := hg (q * (m : ℤ) + (j.1 : ℤ)) hqm_lt
      have hmod := intModFin_mul_add hp hpm q (j.1 : ℤ)
      exact padLocalRule_apply_eq (hRad _) hrm (hloc.trans (by rw [hmod])) (blockWindow m hm w j)
  · funext q j
    dsimp only [blockHomeomorph, Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk]
    rw [NonUniformCA.globalRule_apply]
    exact (padLocalRule_apply (H.localRule (q * (m : ℤ) + (j.1 : ℤ))) m (hRad _) x
      (q * (m : ℤ) + (j.1 : ℤ))).symm.trans
      (congrArg (padLocalRule (H.localRule (q * (m : ℤ) + (j.1 : ℤ))) m (hRad _)).rule
        (blockWindow_twoSidedWindow m hm x q j).symm)

private def castWindow {A : Type u} {r₁ r₂ : ℕ} (h : r₁ = r₂) (w : Fin (2 * r₂ + 1) → A) :
    Fin (2 * r₁ + 1) → A :=
  fun k ↦ w ⟨k.1, by omega⟩

private lemma castWindow_twoSidedWindow {A : Type u} {r₁ r₂ : ℕ} (h : r₁ = r₂)
    (x : ℤ → A) (i : ℤ) :
    castWindow h (Dynamics.twoSidedWindow r₂ x i) = Dynamics.twoSidedWindow r₁ x i := by
  subst h
  rfl

/-- Every `rν-CA` over a finite discrete alphabet `A` is a topological subsystem of a classical
cellular automaton over a finite discrete alphabet `B`. -/
theorem rnuCA_subsystem_of_CA {A : Type u} [Finite A] [TopologicalSpace A] [DiscreteTopology A]
    (H : NonUniformCA A) (r : ℕ) (hH : IsRNUCAWith H r) :
    ∃ (B : Type u) (_ : Fintype B) (_ : TopologicalSpace B) (_ : DiscreteTopology B)
      (f : LocalRule B) (φ : (ℤ → A) → (ℤ → B)),
      Continuous φ ∧ Function.Injective φ ∧ φ ∘ H.globalRule = caGlobalRule f ∘ φ := by
  let RType : Type u := (Fin (2 * r + 1) → A) → A
  let instTR : TopologicalSpace RType := ⊥
  have instDR : DiscreteTopology RType := ⟨rfl⟩
  let B : Type u := A × RType
  let instTB : TopologicalSpace B := @instTopologicalSpaceProd A RType _ instTR
  have instDB : DiscreteTopology B := @instDiscreteTopologyProd A RType _ instTR _ instDR
  let ruleAt : ℤ → RType := fun i w ↦ (H.localRule i).rule (castWindow (hH i) w)
  let φ : (ℤ → A) → (ℤ → B) := fun x i ↦ (x i, ruleAt i)
  let f : LocalRule B :=
    { radius := r
      rule := fun w ↦ ((w ⟨r, by omega⟩).2 (fun k ↦ (w k).1), (w ⟨r, by omega⟩).2) }
  refine ⟨B, Fintype.ofFinite B, instTB, instDB, f, φ, ?_, ?_, ?_⟩
  · refine continuous_pi fun i ↦ ?_
    exact (continuous_apply i).prodMk continuous_const
  · intro x y hxy
    funext i
    exact (Prod.ext_iff.mp (congrFun hxy i)).1
  · funext x i
    simp only [Function.comp_apply, φ, caGlobalRule_apply, f, Dynamics.twoSidedWindow_apply]
    have hcenter : i - (r : ℤ) + (((⟨r, by omega⟩ : Fin (2 * r + 1)).1 : ℕ) : ℤ) = i := by
      change i - (r : ℤ) + (r : ℤ) = i
      omega
    rw [hcenter]
    congr 1
    simp only [ruleAt, NonUniformCA.globalRule_apply]
    exact congrArg (H.localRule i).rule (castWindow_twoSidedWindow (hH i) x i).symm

end ReductionsAndEmbeddings

end Papers.arxiv_1107_5228

end
