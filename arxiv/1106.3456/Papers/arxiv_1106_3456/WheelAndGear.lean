module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. Venkata Subba Reddy, K. Viswanathan
   Iyer, "Conditional and Unique Coloring of Graphs", arXiv:1106.3456 (v1),
   https://arxiv.org/abs/1106.3456v1. Original paper copyright (c) 2011 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.FailedZeroForcing.Products
public import Papers.arxiv_1106_3456.Defs

import Mathlib.Data.ENat.Lattice
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Conditional Chromatic Number of Wheel Graphs and Gear Graphs

Formalizes Definitions 3 and 4 and Theorems 6 and 7 (Section 3, `main.tex`, lines 132–169) of
P. Venkata Subba Reddy and K. Viswanathan Iyer, "Conditional and Unique Coloring of Graphs"
(`arXiv:1106.3456v1`), under standard Lean axioms:

- `Papers.arxiv_1106_3456.thm6`: exact formula for `χ_r(W_n)` (`4 ≤ n`, `3 ≤ r`).
- `Papers.arxiv_1106_3456.gearGraph`: the `n`-gear `G_n` on `Option (Fin (2 * n))`, with
  adjacency, decidability, connectivity, and `maxDegree` APIs.
- `Papers.arxiv_1106_3456.thm7_r_eq_two`, `thm7_r_eq_three`, `thm7_four_le_r`, `thm7`: exact
  piecewise formula for `χ_r(G_n)` (`3 ≤ n`, `2 ≤ r`).

## Source correspondence

- `main.tex` line 132 (Definition 3): `SimpleGraph.wheelGraph` (`PaperLib`).
- `main.tex` lines 134–142 (Section 3, Theorem 6): `thm6`.
- `main.tex` line 143 (Definition 4): `gearGraph`, `gearGraph_def`, `gearGraph_adj_none_some`,
  `gearGraph_adj_some_none`, `gearGraph_adj_some_some`, `gearGraph_adj_none_none`,
  `instDecidableRelGearGraphAdj`, `connected_gearGraph`, `maxDegree_gearGraph`.
- `main.tex` lines 145–169 (Section 3, Theorem 7): `thm7_r_eq_two`, `thm7_r_eq_three`,
  `thm7_four_le_r`, `thm7`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1106_3456

open SimpleGraph

/-! ### Cycle Utilities and Color-Splitting -/

section Helpers

private lemma cycleGraph_adj_of_le {p : ℕ} [NeZero p] (hp : 2 ≤ p) {u v : Fin p} :
    (cycleGraph p).Adj u v ↔ u - v = 1 ∨ v - u = 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 2 := ⟨p - 2, by omega⟩; exact cycleGraph_adj

private lemma cycleGraph_neighborFinset_of_le {p : ℕ} [NeZero p] (hp : 2 ≤ p) (v : Fin p) :
    (cycleGraph p).neighborFinset v = {v - 1, v + 1} := by
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 2 := ⟨p - 2, by omega⟩; exact cycleGraph_neighborFinset

private lemma cycleGraph_degree_of_le {p : ℕ} (hp : 3 ≤ p) (v : Fin p) :
    (cycleGraph p).degree v = 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 3 := ⟨p - 3, by omega⟩; exact cycleGraph_degree_three_le

private lemma fin_val_one_of_le {p : ℕ} [NeZero p] (hp : 2 ≤ p) : (1 : Fin p).val = 1 := by
  change (Fin.ofNat p 1).val = 1; rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]

private lemma fin_val_two_of_le {p : ℕ} [NeZero p] (hp : 3 ≤ p) : (2 : Fin p).val = 2 := by
  change (Fin.ofNat p 2).val = 2; rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]

private lemma fin_val_add_one_of_le {p : ℕ} [NeZero p] (hp : 2 ≤ p) (i : Fin p) :
    (i + 1 : Fin p).val = (i.val + 1) % p := by rw [Fin.val_add, fin_val_one_of_le hp]

private lemma fin_sub_one_val {p : ℕ} [NeZero p] (hp : 2 ≤ p) {i : Fin p} (hi : 0 < i.val) :
    (i - 1 : Fin p).val = i.val - 1 := by
  have h : i = ⟨i.val - 1, by omega⟩ + 1 := Fin.ext (by
    rw [fin_val_add_one_of_le hp]; dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega)
  conv_lhs => rw [h, add_sub_cancel_right]

private lemma fin_add_one_pred_ne {p m : ℕ} [NeZero p] (hp : 2 ≤ p) {f : ℕ → Fin m}
    (h1 : ∀ t < p - 1, f t ≠ f (t + 1)) (h1w : f (p - 1) ≠ f 0) (i : Fin p) :
    f i.val ≠ f (i + 1 : Fin p).val := by
  rw [fin_val_add_one_of_le hp]
  by_cases hi1 : i.val + 1 < p
  · rw [Nat.mod_eq_of_lt hi1]; exact h1 i.val (by omega)
  · have hip : i.val = p - 1 := by have := i.isLt; omega
    rw [hip, show (p - 1 + 1) % p = 0 by rw [Nat.sub_add_cancel (by omega), Nat.mod_self]]
    exact h1w

private lemma cycleGraph_isRDynamicColoring_of_step {p m r : ℕ} [NeZero p] (hp : 3 ≤ p)
    (c : Fin p → Fin m) (hadj : ∀ i : Fin p, c i ≠ c (i + 1))
    (hdist2 : ∀ i : Fin p, c i ≠ c (i + 2)) : (cycleGraph p).IsRDynamicColoring r c := by
  refine isRDynamicColoring_iff.mpr ⟨fun u v huv ↦ ?_, fun v ↦ ?_⟩
  · rw [cycleGraph_adj_of_le (by omega)] at huv; rcases huv with h | h
    · rw [(eq_add_of_sub_eq h).trans (add_comm 1 v)]; exact (hadj v).symm
    · rw [(eq_add_of_sub_eq h).trans (add_comm 1 u)]; exact hadj u
  · rw [isRDynamicAt_iff_card_image, cycleGraph_neighborFinset_of_le (by omega),
      cycleGraph_degree_of_le hp]
    have h2 : (2 : Fin p) = 1 + 1 := Fin.ext (by
      rw [fin_val_two_of_le hp, Fin.val_add, fin_val_one_of_le (by omega),
        Nat.mod_eq_of_lt (by omega)])
    have hne : c (v - 1) ≠ c (v + 1) := by
      have h := hdist2 (v - 1); rwa [h2, ← add_assoc, sub_add_cancel] at h
    rw [Finset.image_insert, Finset.image_singleton, Finset.card_pair hne]; exact min_le_right r 2

private lemma cycleGraph_isRDynamicColoring_of_nat {p m r : ℕ} [NeZero p] (hp : 3 ≤ p)
    (f : ℕ → Fin m) (h1 : ∀ t < p - 1, f t ≠ f (t + 1)) (h1w : f (p - 1) ≠ f 0)
    (h2 : ∀ t < p - 2, f t ≠ f (t + 2)) (h2a : f (p - 2) ≠ f 0) (h2b : f (p - 1) ≠ f 1) :
    (cycleGraph p).IsRDynamicColoring r (fun i : Fin p ↦ f i.val) := by
  refine cycleGraph_isRDynamicColoring_of_step hp _
    (fin_add_one_pred_ne (by omega) h1 h1w) fun i ↦ ?_
  rw [show (i + 2 : Fin p).val = (i.val + 2) % p by rw [Fin.val_add, fin_val_two_of_le hp]]
  by_cases hi2 : i.val + 2 < p
  · rw [Nat.mod_eq_of_lt hi2]; exact h2 i.val (by omega)
  · have := i.isLt; rcases (by omega : i.val = p - 2 ∨ i.val = p - 1) with hip | hip
    · rw [hip, show (p - 2 + 2) % p = 0 by rw [Nat.sub_add_cancel (by omega), Nat.mod_self]]
      exact h2a
    · rw [hip, show (p - 1 + 2) % p = 1 by
        rw [show p - 1 + 2 = p + 1 by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]]
      exact h2b

private lemma exists_rDynamicColoring_succ_of_lt {V : Type*} {G : SimpleGraph V} {r m : ℕ}
    {S : Finset V} {c : V → Fin m} (hc : G.IsRDynamicColoring r c)
    (hlt : (S.image c).card < S.card) :
    ∃ c' : V → Fin (m + 1),
      G.IsRDynamicColoring r c' ∧ (S.image c').card = (S.image c).card + 1 := by
  classical
  obtain ⟨i, hi, j, hj, hij, hceq⟩ : ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ c i = c j := by
    by_contra h; push Not at h
    exact Nat.lt_irrefl _ <| (Finset.card_image_of_injOn fun a ha b hb hab ↦
      by by_contra hne; exact h a ha b hb hne hab).symm.trans_lt hlt
  let c' : V → Fin (m + 1) := fun v ↦ if v = i then Fin.last m else (c v).castSucc
  have hcomp : Fin.lastCases (c i) id ∘ c' = c := by
    ext v; dsimp [c']; split_ifs with hv <;> [subst hv; skip] <;> simp
  have himg : S.image c' = insert (Fin.last m) ((S.image c).image Fin.castSucc) := by
    ext x; simp only [Finset.mem_image, Finset.mem_insert, c']
    refine ⟨fun ⟨v, hv, h⟩ ↦ ?_, ?_⟩
    · subst h; split_ifs <;> [exact Or.inl rfl; exact Or.inr ⟨c v, ⟨v, hv, rfl⟩, rfl⟩]
    · rintro (rfl | ⟨y, ⟨v, hv, rfl⟩, rfl⟩)
      · exact ⟨i, hi, by simp⟩
      · by_cases hvi : v = i <;> [exact ⟨j, hj, by simp [hij.symm, hceq, hvi]⟩;
          exact ⟨v, hv, by simp [hvi]⟩]
  refine ⟨c', isRDynamicColoring_of_comp_injective (f := Fin.lastCases (c i) id) (by rwa [hcomp]),
    ?_⟩
  rw [himg, Finset.card_insert_of_notMem (by
      simp only [Finset.mem_image, not_exists, not_and]
      exact fun y _ hy ↦ Fin.castSucc_ne_last y hy),
    Finset.card_image_of_injective _ (Fin.castSucc_injective m)]

private lemma exists_rDynamicColoring_of_le {V : Type*} {G : SimpleGraph V} {r m L : ℕ}
    {S : Finset V} {c₀ : V → Fin m} (hc₀ : G.IsRDynamicColoring r c₀)
    (hcard : (S.image c₀).card = m) (hmL : m ≤ L) (hLS : L ≤ S.card) :
    ∃ c : V → Fin L, G.IsRDynamicColoring r c ∧ (S.image c).card = L := by
  have hadd (t : ℕ) (hle : (S.image c₀).card + t ≤ S.card) :
      ∃ c' : V → Fin (m + t), G.IsRDynamicColoring r c' ∧ (S.image c').card = m + t := by
    induction t with
    | zero => exact ⟨c₀, hc₀, hcard⟩
    | succ t ih =>
      obtain ⟨c₁, hc₁, _⟩ := ih (by omega)
      obtain ⟨c', hc', _⟩ := exists_rDynamicColoring_succ_of_lt (S := S) hc₁ (by omega)
      exact ⟨c', hc', by omega⟩
  obtain ⟨c₁, hc₁, hcard₁⟩ := hadd (L - m) (by omega)
  refine ⟨Fin.cast (by omega) ∘ c₁, hc₁.of_injective_comp (Fin.cast_injective _), ?_⟩
  rw [show S.image (Fin.cast (by omega) ∘ c₁) = (S.image c₁).image (Fin.cast (by omega)) from
    Finset.image_image.symm, Finset.card_image_of_injective _ (Fin.cast_injective _)]
  omega

private lemma exists_fin_drop_color {V : Type*} {k : ℕ} (c : Option V → Fin k)
    (hne : ∀ i : V, c (some i) ≠ c none) :
    ∃ (m : ℕ) (c' : V → Fin m) (g : Fin m → Fin k),
      m + 1 = k ∧ Function.Injective g ∧ (∀ i, g (c' i) = c (some i)) := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.pos_iff_nonempty.mpr ⟨c none⟩).ne'
  have hcard : Fintype.card {x : Fin (m + 1) // x ≠ c none} = Fintype.card (Fin m) := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_fin]; simp
  let e : {x : Fin (m + 1) // x ≠ c none} ≃ Fin m := Fintype.equivOfCardEq hcard
  exact ⟨m, fun i ↦ e ⟨c (some i), hne i⟩, Subtype.val ∘ e.symm, rfl,
    Subtype.val_injective.comp e.symm.injective, fun i ↦ by simp⟩

private lemma card_image_some_eq {p m k : ℕ} {S : Finset (Fin p)} {c : Option (Fin p) → Fin k}
    {c' : Fin p → Fin m} {g : Fin m → Fin k} (hinj : Function.Injective g)
    (hcomp : ∀ i, g (c' i) = c (some i)) : ((S.image some).image c).card = (S.image c').card := by
  rw [Finset.image_image,
    Finset.image_congr (f := c ∘ some) (g := g ∘ c') fun j _ ↦ (hcomp j).symm,
    ← Finset.image_image, Finset.card_image_of_injective _ hinj]

private lemma two_le_card_image_of_insert_none {p m k : ℕ} {S : Finset (Fin p)}
    {c : Option (Fin p) → Fin k} {c' : Fin p → Fin m} {g : Fin m → Fin k}
    (hinj : Function.Injective g) (hcomp : ∀ i, g (c' i) = c (some i))
    (h3 : 3 ≤ ((insert none (S.image some)).image c).card) : 2 ≤ (S.image c').card := by
  rw [Finset.image_insert] at h3
  have hle := Finset.card_insert_le (c none) ((S.image some).image c)
  rw [card_image_some_eq hinj hcomp] at hle; omega

private lemma condChromaticNumber_add_one_le {V W : Type*} [Finite V] [Nonempty V]
    [Finite W] [Nonempty W] {G : SimpleGraph V} {H : SimpleGraph W} {r s : ℕ} (hr : 0 < r)
    (hs : 0 < s) (hdrop : ∀ k, G.RDynamicColorable r k → H.RDynamicColorable s (k - 1)) :
    condChromaticNumber H s + 1 ≤ condChromaticNumber G r := by
  have hg_ne : condChromaticNumber G r ≠ ⊤ := by
    rw [condChromaticNumber_eq_rDynamicChromaticNumber hr]
    exact rDynamicChromaticNumber_ne_top_of_finite _ _
  set k := (condChromaticNumber G r).toNat
  have hk_eq : condChromaticNumber G r = k := (ENat.natCast_toNat hg_ne).symm
  have hk_pos : 0 < k := by
    have hpos := condChromaticNumber_pos (G := G) hr; rwa [hk_eq, Nat.cast_pos] at hpos
  have hle : condChromaticNumber H s ≤ (k - 1 : ℕ) :=
    (condChromaticNumber_le_iff_rDynamic hs).mpr
      (hdrop k (condChromaticNumber_spec hr).rDynamicColorable)
  rw [hk_eq]; exact (add_le_add hle le_rfl).trans_eq (by norm_cast; omega)

end Helpers

/-! ### Conditional Coloring of Wheel Graphs -/

section WheelGraph

private lemma wheelGraph_neighborFinset_none (p : ℕ) :
    (wheelGraph p).neighborFinset none = Finset.univ.image some := by
  ext x; cases x <;> simp [mem_neighborFinset]

private lemma wheelGraph_degree_none (p : ℕ) : (wheelGraph p).degree none = p := by
  rw [degree, wheelGraph_neighborFinset_none, Finset.card_image_of_injective _
    (Option.some_injective _), Finset.card_univ, Fintype.card_fin]

private lemma wheelGraph_neighborFinset_some (p : ℕ) (i : Fin p) :
    (wheelGraph p).neighborFinset (some i) =
      insert none (((cycleGraph p).neighborFinset i).image some) := by
  ext x; cases x <;> simp [mem_neighborFinset]

private lemma wheelGraph_degree_some {p : ℕ} (hp : 3 ≤ p) (i : Fin p) :
    (wheelGraph p).degree (some i) = 3 := by
  rw [degree, wheelGraph_neighborFinset_some, Finset.card_insert_of_notMem (by simp),
    Finset.card_image_of_injective _ (Option.some_injective _), ← degree,
    cycleGraph_degree_of_le hp]

private lemma rDynamicColorable_cycleGraph_of_wheelGraph {n r k : ℕ}
    (hn : 4 ≤ n) (hr : 3 ≤ r) (hcol : (wheelGraph (n - 1)).RDynamicColorable r k) :
    (cycleGraph (n - 1)).RDynamicColorable r (k - 1) := by
  obtain ⟨c, hc⟩ := rDynamicColorable_iff.mp hcol
  obtain ⟨m, c', g, rfl, hinj, hcomp⟩ := exists_fin_drop_color c fun i ↦
    (hc.isProperColoring (wheelGraph_adj_none_some (n - 1) i)).symm
  simp only [Nat.add_sub_cancel]
  refine rDynamicColorable_iff.mpr ⟨c', isRDynamicColoring_iff.mpr ⟨?_, fun i ↦ ?_⟩⟩
  · exact fun i j hij heq ↦ hc.isProperColoring
      (show (wheelGraph (n - 1)).Adj (some i) (some j) from hij)
      (by simpa [hcomp] using congrArg g heq)
  · rw [isRDynamicAt_iff_card_image, cycleGraph_degree_of_le (by omega), min_eq_right (by omega)]
    have hat := hc.at (some i)
    rw [isRDynamicAt_iff_card_image, wheelGraph_degree_some (by omega),
      wheelGraph_neighborFinset_some, min_eq_right hr] at hat
    exact two_le_card_image_of_insert_none hinj hcomp hat

private lemma wheelGraph_rDynamicColorable_of_cycle {n r L : ℕ}
    (hn : 4 ≤ n) (hr : 3 ≤ r) (hL : min r (n - 1) ≤ L)
    {c : Fin (n - 1) → Fin L} (hc : (cycleGraph (n - 1)).IsRDynamicColoring r c)
    (hsurj : Function.Surjective c) :
    (wheelGraph (n - 1)).RDynamicColorable r (L + 1) := by
  let c' : Option (Fin (n - 1)) → Fin (L + 1) | none => Fin.last L | some i => (c i).castSucc
  refine rDynamicColorable_iff.mpr ⟨c', isRDynamicColoring_iff.mpr ⟨?_, fun v ↦ ?_⟩⟩
  · rintro (_ | i) (_ | j) huv
    · exact absurd huv (wheelGraph_adj_none_none (n - 1))
    · exact (Fin.castSucc_ne_last (c j)).symm
    · exact Fin.castSucc_ne_last (c i)
    · exact (Fin.castSucc_injective L).ne (hc.isProperColoring huv)
  · rw [isRDynamicAt_iff_card_image]
    have hcs : c' ∘ some = Fin.castSucc ∘ c := rfl
    cases v with
    | none =>
      have himg : Finset.univ.image c = Finset.univ := Finset.eq_univ_iff_forall.mpr fun x ↦
        Finset.mem_image.mpr (let ⟨i, hi⟩ := hsurj x; ⟨i, Finset.mem_univ _, hi⟩)
      rw [wheelGraph_degree_none, wheelGraph_neighborFinset_none, Finset.image_image, hcs,
        ← Finset.image_image, himg, Finset.card_image_of_injective _ (Fin.castSucc_injective L),
        Finset.card_univ, Fintype.card_fin]
      exact hL
    | some i =>
      rw [wheelGraph_degree_some (by omega), wheelGraph_neighborFinset_some, min_eq_right hr,
        Finset.image_insert, Finset.image_image, Finset.card_insert_of_notMem (by
          simp only [Finset.mem_image, Function.comp_apply, not_exists, not_and, c']
          exact fun j _ hj ↦ Fin.castSucc_ne_last (c j) hj),
        hcs, ← Finset.image_image, Finset.card_image_of_injective _ (Fin.castSucc_injective L)]
      have hat := hc.at i
      rw [isRDynamicAt_iff_card_image, cycleGraph_degree_of_le (by omega),
        min_eq_right (by omega)] at hat; omega

/-- Conditional chromatic number of the wheel graph `wheelGraph (n - 1)` for `4 ≤ n` and
`3 ≤ r`. -/
theorem thm6 {n r : ℕ} (hn : 4 ≤ n) (hr : 3 ≤ r) :
    condChromaticNumber (wheelGraph (n - 1)) r =
      if (r : ℕ∞) ≤ condChromaticNumber (cycleGraph (n - 1)) r then
        condChromaticNumber (cycleGraph (n - 1)) r + 1
      else min r (n - 1) + 1 := by
  have hrpos : 0 < r := by omega
  have : NeZero (n - 1) := ⟨by omega⟩
  have hcyc_ne : condChromaticNumber (cycleGraph (n - 1)) r ≠ ⊤ := by
    rw [condChromaticNumber_eq_rDynamicChromaticNumber hrpos]
    exact rDynamicChromaticNumber_ne_top_of_finite _ _
  set m := (condChromaticNumber (cycleGraph (n - 1)) r).toNat
  have hm_eq : condChromaticNumber (cycleGraph (n - 1)) r = m := (ENat.natCast_toNat hcyc_ne).symm
  have hspec := condChromaticNumber_spec (G := cycleGraph (n - 1)) hrpos
  obtain ⟨c₀, hc₀⟩ := conditionalColorable_iff.mp hspec
  have hm_le_n : m ≤ n - 1 := by simpa [Fintype.card_fin] using hspec.card_le
  split_ifs with hle
  · refine le_antisymm ?_ (condChromaticNumber_add_one_le hrpos hrpos
      (fun k hk ↦ rDynamicColorable_cycleGraph_of_wheelGraph hn hr hk))
    have hrm : r ≤ m := by rw [hm_eq, Nat.cast_le] at hle; exact hle
    have hw := wheelGraph_rDynamicColorable_of_cycle hn hr (le_trans (min_le_left _ _) hrm)
      hc₀.isRDynamicColoring hc₀.surjective
    rw [hm_eq]; exact ((condChromaticNumber_le_iff_rDynamic hrpos).mpr hw).trans_eq (by norm_cast)
  · refine le_antisymm ?_ (by
      rw [condChromaticNumber_eq_rDynamicChromaticNumber hrpos]
      simpa [wheelGraph_degree_none] using
        min_add_one_le_rDynamicChromaticNumber_of_degree (G := wheelGraph (n - 1)) (v := none) r)
    have hmr : m < r := by rw [hm_eq, Nat.cast_le] at hle; omega
    set L := min r (n - 1); let S : Finset (Fin (n - 1)) := Finset.univ
    have himg : (S.image c₀).card = m := by
      rw [show S.image c₀ = Finset.univ from Finset.eq_univ_iff_forall.mpr fun x ↦
        Finset.mem_image.mpr (let ⟨i, hi⟩ := hc₀.surjective x; ⟨i, Finset.mem_univ _, hi⟩),
        Finset.card_univ, Fintype.card_fin]
    obtain ⟨c, hc, hcard⟩ := exists_rDynamicColoring_of_le (L := L)
      hc₀.isRDynamicColoring himg (by omega) (by simp [S, L])
    have hsurj : Function.Surjective c := fun y ↦ by
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (by
        rw [Finset.eq_univ_of_card (S.image c) (by simpa using hcard)]; exact Finset.mem_univ y)
      exact ⟨i, hi⟩
    have hw := wheelGraph_rDynamicColorable_of_cycle hn hr (le_refl L) hc hsurj
    exact ((condChromaticNumber_le_iff_rDynamic hrpos).mpr hw).trans_eq (by norm_cast)

end WheelGraph

/-! ### Gear Graphs and Their Conditional Chromatic Number -/

section GearGraphDef

/-- The **`n`-gear graph** `gearGraph n` on `Option (Fin (2 * n))` (`2n + 1` vertices):
the center vertex `none` is adjacent to every cycle vertex `some i` with `i.val % 2 = 0`, and
cycle vertices form `cycleGraph (2 * n)`. -/
def gearGraph (n : ℕ) : SimpleGraph (Option (Fin (2 * n))) where
  Adj
    | none, none => False
    | none, some i => i.val % 2 = 0
    | some i, none => i.val % 2 = 0
    | some i, some j => (cycleGraph (2 * n)).Adj i j
  symm.symm
    | none, none => id
    | none, some _ => id
    | some _, none => id
    | some _, some _ => (cycleGraph (2 * n)).adj_symm
  loopless.irrefl
    | none => id
    | some i => (cycleGraph (2 * n)).loopless.irrefl i

@[simp, grind =]
theorem gearGraph_adj_none_some (n : ℕ) (i : Fin (2 * n)) :
    (gearGraph n).Adj none (some i) ↔ i.val % 2 = 0 := Iff.rfl

@[simp, grind =]
theorem gearGraph_adj_some_none (n : ℕ) (i : Fin (2 * n)) :
    (gearGraph n).Adj (some i) none ↔ i.val % 2 = 0 := Iff.rfl

@[simp, grind =]
theorem gearGraph_adj_some_some (n : ℕ) (i j : Fin (2 * n)) :
    (gearGraph n).Adj (some i) (some j) ↔ (cycleGraph (2 * n)).Adj i j := Iff.rfl

/-- The center vertex `none` is not adjacent to itself in `gearGraph n`. -/
theorem gearGraph_adj_none_none (n : ℕ) : ¬ (gearGraph n).Adj none none := id

/-- Definitional unfolding of adjacency in `gearGraph`. -/
theorem gearGraph_def (n : ℕ) (x y : Option (Fin (2 * n))) :
    (gearGraph n).Adj x y = match x, y with
      | none, none => False
      | none, some i => i.val % 2 = 0
      | some i, none => i.val % 2 = 0
      | some i, some j => (cycleGraph (2 * n)).Adj i j := by cases x <;> cases y <;> simp

/-- Adjacency in `gearGraph n` is decidable. -/
instance instDecidableRelGearGraphAdj (n : ℕ) : DecidableRel (gearGraph n).Adj
  | none, none => isFalse (gearGraph_adj_none_none n)
  | none, some i => decidable_of_iff' _ (gearGraph_adj_none_some n i)
  | some i, none => decidable_of_iff' _ (gearGraph_adj_some_none n i)
  | some i, some j => decidable_of_iff' _ (gearGraph_adj_some_some n i j)

/-- For `1 ≤ n`, `gearGraph n` is connected. -/
theorem connected_gearGraph {n : ℕ} (hn : 1 ≤ n) : (gearGraph n).Connected := by
  have : NeZero (2 * n) := ⟨by omega⟩
  have hreach : ∀ k : ℕ, (hk : k < 2 * n) → (gearGraph n).Reachable none (some ⟨k, hk⟩) := by
    intro k; induction k with
    | zero => intro hk; exact ((gearGraph_adj_none_some n ⟨0, hk⟩).mpr (by simp)).reachable
    | succ k ih =>
      intro hk; refine (ih (by omega)).trans (Adj.reachable ?_)
      rw [gearGraph_adj_some_some, cycleGraph_adj_of_le (by omega)]
      right; apply sub_eq_of_eq_add; rw [add_comm (1 : Fin (2 * n))]; ext
      rw [fin_val_add_one_of_le (by omega), Nat.mod_eq_of_lt (by omega)]
  have hnone : ∀ x : Option (Fin (2 * n)), (gearGraph n).Reachable none x
    | none => Reachable.refl none
    | some i => hreach i.val i.isLt
  exact ⟨fun x y ↦ (hnone x).symm.trans (hnone y)⟩

private def gearEvenFinset (n : ℕ) : Finset (Fin (2 * n)) :=
  Finset.univ.filter (fun i : Fin (2 * n) ↦ i.val % 2 = 0)

private lemma mem_gearEvenFinset {n : ℕ} {i : Fin (2 * n)} :
    i ∈ gearEvenFinset n ↔ i.val % 2 = 0 := by simp [gearEvenFinset]

private lemma card_gearEvenFinset (n : ℕ) : (gearEvenFinset n).card = n := by
  let f : Fin n → Fin (2 * n) := fun k ↦ ⟨2 * k.val, by omega⟩
  have hf : Function.Injective f := fun a b h ↦
    Fin.ext (by have := congrArg Fin.val h; dsimp [f] at this; omega)
  have himg : gearEvenFinset n = Finset.univ.image f := by
    ext i; simp only [mem_gearEvenFinset, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun hi ↦ ⟨⟨i.val / 2, by omega⟩, Fin.ext (by dsimp [f]; omega)⟩,
      fun ⟨k, hk⟩ ↦ by subst hk; dsimp [f]; omega⟩
  rw [himg, Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]

private lemma neighborFinset_gearGraph_none (n : ℕ) :
    (gearGraph n).neighborFinset none = (gearEvenFinset n).image some := by
  ext x; cases x <;> simp [mem_neighborFinset, mem_gearEvenFinset]

private lemma degree_gearGraph_none (n : ℕ) : (gearGraph n).degree none = n := by
  rw [degree, neighborFinset_gearGraph_none,
    Finset.card_image_of_injective _ (Option.some_injective _), card_gearEvenFinset]

private lemma neighborFinset_gearGraph_some_even {n : ℕ} {i : Fin (2 * n)} (hi : i.val % 2 = 0) :
    (gearGraph n).neighborFinset (some i) =
      insert none (((cycleGraph (2 * n)).neighborFinset i).image some) := by
  ext x; cases x <;> simp [mem_neighborFinset, hi]

private lemma degree_gearGraph_some_even {n : ℕ} (hn : 2 ≤ n) {i : Fin (2 * n)}
    (hi : i.val % 2 = 0) : (gearGraph n).degree (some i) = 3 := by
  rw [degree, neighborFinset_gearGraph_some_even hi, Finset.card_insert_of_notMem (by simp),
    Finset.card_image_of_injective _ (Option.some_injective _), ← degree,
    cycleGraph_degree_of_le (by omega)]

private lemma neighborFinset_gearGraph_some_odd {n : ℕ} {i : Fin (2 * n)} (hi : i.val % 2 ≠ 0) :
    (gearGraph n).neighborFinset (some i) =
      ((cycleGraph (2 * n)).neighborFinset i).image some := by
  ext x; cases x <;> simp [mem_neighborFinset, hi]

private lemma degree_gearGraph_some_odd {n : ℕ} (hn : 2 ≤ n) {i : Fin (2 * n)}
    (hi : i.val % 2 ≠ 0) : (gearGraph n).degree (some i) = 2 := by
  rw [degree, neighborFinset_gearGraph_some_odd hi,
    Finset.card_image_of_injective _ (Option.some_injective _), ← degree,
    cycleGraph_degree_of_le (by omega)]

/-- For `3 ≤ n`, the maximum degree of `gearGraph n` equals `n` (attained at the center). -/
theorem maxDegree_gearGraph {n : ℕ} (hn : 3 ≤ n) : (gearGraph n).maxDegree = n := by
  refine le_antisymm (maxDegree_le_of_forall_degree_le _ n fun v ↦ ?_) ?_
  · cases v with
    | none => rw [degree_gearGraph_none]
    | some i =>
      by_cases hi : i.val % 2 = 0
      · rw [degree_gearGraph_some_even (by omega) hi]; omega
      · rw [degree_gearGraph_some_odd (by omega) hi]; omega
  · have h := (gearGraph n).degree_le_maxDegree none; rwa [degree_gearGraph_none] at h

end GearGraphDef

/-! ### Exact Conditional Chromatic Number of Gear Graphs -/

section GearGraphColoring

private lemma four_le_condChromaticNumber_gearGraph_two {n : ℕ} (hn : 3 ≤ n) :
    (4 : ℕ∞) ≤ condChromaticNumber (gearGraph n) 2 := by
  have : NeZero (2 * n) := ⟨by omega⟩
  change ((4 : ℕ) : ℕ∞) ≤ condChromaticNumber (gearGraph n) 2
  rw [le_condChromaticNumber_iff (by omega)]
  intro m hm hcol; obtain ⟨c, hc⟩ := rDynamicColorable_iff.mp hcol
  let v0 : Fin (2 * n) := ⟨0, by omega⟩; let v1 : Fin (2 * n) := ⟨1, by omega⟩
  let v2 : Fin (2 * n) := ⟨2, by omega⟩; let v3 : Fin (2 * n) := ⟨3, by omega⟩
  let v4 : Fin (2 * n) := ⟨4, by omega⟩
  have hstep : ∀ a b : Fin (2 * n), a.val + 1 = b.val → a + 1 = b := fun a b h ↦ Fin.ext (by
    rw [fin_val_add_one_of_le (by omega), h]; exact Nat.mod_eq_of_lt b.isLt)
  have hs0 := hstep v0 v1 rfl; have hs1 := hstep v1 v2 rfl
  have hs2 := hstep v2 v3 rfl; have hs3 := hstep v3 v4 rfl
  have hadj : ∀ a b : Fin (2 * n), a + 1 = b → c (some a) ≠ c (some b) := fun a b h ↦
    hc.isProperColoring (by
      rw [gearGraph_adj_some_some, ← h]; exact TauCeti.cycleGraph_adj_add_one (by omega) a)
  have hodd2 : ∀ a b d : Fin (2 * n),
      b.val % 2 ≠ 0 → a + 1 = b → b + 1 = d → c (some a) ≠ c (some d) := by
    intro a b d hb hab hbd heq; have hat := hc.at (some b)
    rw [isRDynamicAt_iff_card_image, degree_gearGraph_some_odd (by omega) hb,
      neighborFinset_gearGraph_some_odd hb, cycleGraph_neighborFinset_of_le (by omega),
      sub_eq_of_eq_add hab.symm, hbd] at hat
    have h2 : 2 ≤ ({c (some a), c (some d)} : Finset (Fin m)).card := by
      simpa [Finset.image_insert, Finset.image_singleton] using hat
    rw [heq, Finset.pair_eq_singleton, Finset.card_singleton] at h2; omega
  have h2_dyn : 2 ≤ ({c none, c (some v1), c (some v3)} : Finset (Fin m)).card := by
    have hat := hc.at (some v2)
    rw [isRDynamicAt_iff_card_image, degree_gearGraph_some_even (by omega) (by simp [v2]),
      neighborFinset_gearGraph_some_even (by simp [v2]),
      cycleGraph_neighborFinset_of_le (by omega), sub_eq_of_eq_add hs1.symm, hs2] at hat
    simpa [Finset.image_insert, Finset.image_singleton] using hat
  have h2_ne : c none ≠ c (some v1) ∨ c none ≠ c (some v3) ∨ c (some v1) ≠ c (some v3) := by
    by_contra h; push Not at h; rcases h with ⟨h1, h2, _⟩
    rw [← h1, ← h2] at h2_dyn; simp at h2_dyn
  have hv : ∀ {x y : Fin m}, x ≠ y → x.val ≠ y.val := fun h ↦ Fin.val_injective.ne h
  have h01 := hv (hadj v0 v1 hs0); have h12 := hv (hadj v1 v2 hs1)
  have h23 := hv (hadj v2 v3 hs2); have h34 := hv (hadj v3 v4 hs3)
  have h02 := hv (hodd2 v0 v1 v2 (by simp [v1]) hs0 hs1)
  have h24 := hv (hodd2 v2 v3 v4 (by simp [v3]) hs2 hs3)
  have hn0 := hv (hc.isProperColoring ((gearGraph_adj_none_some n v0).mpr (by simp [v0])))
  have hn2 := hv (hc.isProperColoring ((gearGraph_adj_none_some n v2).mpr (by simp [v2])))
  have hn4 := hv (hc.isProperColoring ((gearGraph_adj_none_some n v4).mpr (by simp [v4])))
  have ha := (c none).isLt; have hb0 := (c (some v0)).isLt; have hb1 := (c (some v1)).isLt
  have hb2 := (c (some v2)).isLt; have hb3 := (c (some v3)).isLt; have hb4 := (c (some v4)).isLt
  have heq1 : (c none).val = (c (some v1)).val := by omega
  have heq3 : (c none).val = (c (some v3)).val := by omega
  rcases h2_ne with h | h | h <;> exact absurd (hv h) (by omega)

private lemma gearGraph_rDynamicColorable_two_of_nat {n : ℕ} (hn : 3 ≤ n) (f : ℕ → Fin 4)
    (hlt3 : ∀ t < 2 * n, f t ≠ 3)
    (h1 : ∀ t < 2 * n - 1, f t ≠ f (t + 1)) (h1w : f (2 * n - 1) ≠ f 0)
    (hodd : ∀ t < 2 * n - 1, t % 2 = 1 → f (t - 1) ≠ f (t + 1))
    (hoddw : f (2 * n - 2) ≠ f 0) (h02 : f 0 ≠ f 2) :
    (gearGraph n).RDynamicColorable 2 4 := by
  have : NeZero (2 * n) := ⟨by omega⟩
  let c : Option (Fin (2 * n)) → Fin 4 | none => 3 | some i => f i.val
  have hadj := fin_add_one_pred_ne (p := 2 * n) (by omega) h1 h1w
  refine rDynamicColorable_iff.mpr ⟨c, isRDynamicColoring_iff.mpr ⟨?_, fun v ↦ ?_⟩⟩
  · rintro (_ | i) (_ | j) huv
    · exact absurd huv (gearGraph_adj_none_none n)
    · exact (hlt3 j.val j.isLt).symm
    · exact hlt3 i.val i.isLt
    · rw [gearGraph_adj_some_some, cycleGraph_adj_of_le (by omega)] at huv
      rcases huv with h | h
      · rw [(eq_add_of_sub_eq h).trans (add_comm 1 j)]; exact (hadj j).symm
      · rw [(eq_add_of_sub_eq h).trans (add_comm 1 i)]; exact hadj i
  · rw [isRDynamicAt_iff_card_image]
    cases v with
    | none =>
      rw [degree_gearGraph_none, min_eq_left (by omega)]
      refine (Finset.card_pair (show c (some ⟨0, by omega⟩) ≠
        c (some ⟨2, by omega⟩) from h02)).symm.trans_le (Finset.card_le_card ?_)
      exact Finset.insert_subset_iff.mpr
        ⟨Finset.mem_image_of_mem (a := some ⟨0, by omega⟩) c (by simp [mem_neighborFinset]),
         Finset.singleton_subset_iff.mpr
           (Finset.mem_image_of_mem (a := some ⟨2, by omega⟩) c (by simp [mem_neighborFinset]))⟩
    | some i =>
      by_cases hi : i.val % 2 = 0
      · rw [degree_gearGraph_some_even (by omega) hi, min_eq_left (by omega)]
        refine (Finset.card_pair (show c none ≠ c (some (i + 1)) from
          (hlt3 _ (i + 1).isLt).symm)).symm.trans_le (Finset.card_le_card ?_)
        refine Finset.insert_subset_iff.mpr
          ⟨Finset.mem_image_of_mem (a := none) c (by simp [mem_neighborFinset, hi]),
           Finset.singleton_subset_iff.mpr (Finset.mem_image_of_mem (a := some (i + 1)) c ?_)⟩
        rw [mem_neighborFinset, gearGraph_adj_some_some]
        exact TauCeti.cycleGraph_adj_add_one (by omega) i
      · rw [degree_gearGraph_some_odd (by omega) hi, min_eq_left (by omega),
          neighborFinset_gearGraph_some_odd hi, cycleGraph_neighborFinset_of_le (by omega)]
        simp only [Finset.image_insert, Finset.image_singleton]
        rw [Finset.card_pair (by
          change f (i - 1 : Fin (2 * n)).val ≠ f (i + 1 : Fin (2 * n)).val
          rw [fin_sub_one_val (by omega) (by omega), fin_val_add_one_of_le (by omega)]
          by_cases hi1 : i.val + 1 < 2 * n
          · rw [Nat.mod_eq_of_lt hi1]; exact hodd i.val (by omega) (by omega)
          · have hip : i.val = 2 * n - 1 := by have := i.isLt; omega
            rw [hip, show 2 * n - 1 - 1 = 2 * n - 2 by omega, Nat.sub_add_cancel (by omega),
              Nat.mod_self]; exact hoddw)]

private lemma gearGraph_rDynamicColorable_two_four {n : ℕ} (hn : 3 ≤ n) :
    (gearGraph n).RDynamicColorable 2 4 := by
  let p := 2 * n
  rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with hn0 | hn1 | hn2
  · exact gearGraph_rDynamicColorable_two_of_nat hn (fun t ↦ ⟨t % 3, by omega⟩)
      (fun t _ ↦ by simp [Fin.ext_iff]; omega) (fun t _ ↦ by simp [Fin.ext_iff]; omega)
      (by simp [Fin.ext_iff]; omega) (fun t _ _ ↦ by simp [Fin.ext_iff]; omega)
      (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff])
  · have hn4 : 4 ≤ n := by omega
    let f : ℕ → Fin 4 := fun t ↦ if t = p - 3 then 0 else if t = p - 2 then 2
      else if t = p - 1 then 1 else ⟨t % 3, by omega⟩
    exact gearGraph_rDynamicColorable_two_of_nat hn f
      (fun t _ ↦ by dsimp [f]; (split_ifs <;> simp [Fin.ext_iff]); omega)
      (fun t ht ↦ by dsimp [f]; split_ifs <;> simp [Fin.ext_iff] <;> omega)
      (by dsimp [f]; split_ifs <;> simp [Fin.ext_iff] <;> omega)
      (fun t ht hodd ↦ by dsimp [f]; split_ifs <;> simp [Fin.ext_iff] <;> omega)
      (by dsimp [f]; split_ifs <;> simp [Fin.ext_iff] <;> omega)
      (by dsimp [f]; split_ifs <;> simp [Fin.ext_iff] <;> omega)
  · have hn5 : 5 ≤ n := by omega
    let f : ℕ → Fin 4 := fun t ↦ if t = p - 1 then 1 else ⟨t % 3, by omega⟩
    exact gearGraph_rDynamicColorable_two_of_nat hn f
      (fun t _ ↦ by dsimp [f]; (split_ifs <;> simp [Fin.ext_iff]); omega)
      (fun t ht ↦ by dsimp [f]; split_ifs <;> simp [Fin.ext_iff] <;> omega)
      (by dsimp [f]; split_ifs <;> simp [Fin.ext_iff] <;> omega)
      (fun t ht hodd ↦ by dsimp [f]; split_ifs <;> simp [Fin.ext_iff] <;> omega)
      (by dsimp [f]; split_ifs <;> simp [Fin.ext_iff] <;> omega)
      (by dsimp [f]; (split_ifs <;> simp [Fin.ext_iff]); omega)

/-- For `3 ≤ n`, `χ_2(G_n) = 4`. -/
theorem thm7_r_eq_two {n : ℕ} (hn : 3 ≤ n) :
    condChromaticNumber (gearGraph n) 2 = 4 :=
  le_antisymm ((condChromaticNumber_le_iff_rDynamic (by omega)).mpr
    (gearGraph_rDynamicColorable_two_four hn)) (four_le_condChromaticNumber_gearGraph_two hn)

private lemma rDynamicColorable_cycleGraph_of_gearGraph_three {n k : ℕ} (hn : 3 ≤ n)
    (hcol : (gearGraph n).RDynamicColorable 3 k) :
    (cycleGraph (2 * n)).RDynamicColorable 2 (k - 1) := by
  have : NeZero (2 * n) := ⟨by omega⟩
  obtain ⟨c, hc⟩ := rDynamicColorable_iff.mp hcol
  have hne : ∀ i : Fin (2 * n), c (some i) ≠ c none := by
    intro i; by_cases hi : i.val % 2 = 0
    · exact (hc.isProperColoring ((gearGraph_adj_none_some n i).mpr hi)).symm
    · have hi1 : (i - 1 : Fin (2 * n)).val % 2 = 0 := by
        rw [fin_sub_one_val (by omega) (by omega)]; omega
      have hat := hc.at (some (i - 1))
      rw [isRDynamicAt_iff_card_image, degree_gearGraph_some_even (by omega) hi1,
        neighborFinset_gearGraph_some_even hi1, cycleGraph_neighborFinset_of_le (by omega),
        sub_add_cancel] at hat
      intro heq
      have hmin : 3 ≤ ({c (some (i - 1 - 1)), c (some i)} : Finset (Fin k)).card := by
        simpa [Finset.image_insert, Finset.image_singleton, ← heq] using hat
      exact absurd hmin (not_le_of_gt (Nat.lt_succ_of_le Finset.card_le_two))
  obtain ⟨m, c', g, rfl, hinj, hcomp⟩ := exists_fin_drop_color c hne
  simp only [Nat.add_sub_cancel]
  refine rDynamicColorable_iff.mpr ⟨c', isRDynamicColoring_iff.mpr ⟨?_, fun i ↦ ?_⟩⟩
  · exact fun i j hij heq ↦ hc.isProperColoring
      (show (gearGraph n).Adj (some i) (some j) from hij) (by simpa [hcomp] using congrArg g heq)
  · rw [isRDynamicAt_iff_card_image, cycleGraph_degree_of_le (by omega), min_eq_left (by omega)]
    have hat := hc.at (some i); rw [isRDynamicAt_iff_card_image] at hat
    by_cases hi : i.val % 2 = 0
    · rw [degree_gearGraph_some_even (by omega) hi, neighborFinset_gearGraph_some_even hi] at hat
      exact two_le_card_image_of_insert_none hinj hcomp (by simpa using hat)
    · rw [degree_gearGraph_some_odd (by omega) hi, neighborFinset_gearGraph_some_odd hi,
        card_image_some_eq hinj hcomp] at hat
      exact le_trans (by decide) hat

private lemma gearGraph_rDynamicColorable_of_cycle {n r L : ℕ}
    (hn : 3 ≤ n) (c : Fin (2 * n) → Fin L)
    (hc : (cycleGraph (2 * n)).IsRDynamicColoring 2 c)
    (heven : min r n ≤ ((gearEvenFinset n).image c).card) :
    (gearGraph n).RDynamicColorable r (L + 1) := by
  let c' : Option (Fin (2 * n)) → Fin (L + 1) | none => Fin.last L | some i => (c i).castSucc
  refine rDynamicColorable_iff.mpr ⟨c', isRDynamicColoring_iff.mpr ⟨?_, fun v ↦ ?_⟩⟩
  · rintro (_ | i) (_ | j) huv
    · exact absurd huv (gearGraph_adj_none_none n)
    · exact (Fin.castSucc_ne_last (c j)).symm
    · exact Fin.castSucc_ne_last (c i)
    · exact (Fin.castSucc_injective L).ne (hc.isProperColoring huv)
  · rw [isRDynamicAt_iff_card_image]
    have hcs : c' ∘ some = Fin.castSucc ∘ c := rfl
    cases v with
    | none =>
      rw [degree_gearGraph_none, neighborFinset_gearGraph_none, Finset.image_image, hcs,
        ← Finset.image_image, Finset.card_image_of_injective _ (Fin.castSucc_injective L)]
      exact heven
    | some i =>
      have hat := hc.at i
      rw [isRDynamicAt_iff_card_image, cycleGraph_degree_of_le (by omega),
        min_eq_left (by omega)] at hat
      by_cases hi : i.val % 2 = 0
      · rw [degree_gearGraph_some_even (by omega) hi, neighborFinset_gearGraph_some_even hi,
          Finset.image_insert, Finset.image_image, Finset.card_insert_of_notMem (by
            simp only [Finset.mem_image, Function.comp_apply, not_exists, not_and, c']
            exact fun j _ hj ↦ Fin.castSucc_ne_last (c j) hj),
          hcs, ← Finset.image_image, Finset.card_image_of_injective _ (Fin.castSucc_injective L)]
        have := min_le_right r 3; omega
      · rw [degree_gearGraph_some_odd (by omega) hi, neighborFinset_gearGraph_some_odd hi,
          Finset.image_image, hcs, ← Finset.image_image,
          Finset.card_image_of_injective _ (Fin.castSucc_injective L)]
        exact (min_le_right r 2).trans hat

private lemma mod3Tail4_spec {n : ℕ} (hn : 5 ≤ n) {a b : Fin 4} (v : Fin 4 → Fin 4)
    (ha : (2 * n - 6) % 3 = a.val) (hb : (2 * n - 5) % 3 = b.val)
    (hok : b ≠ v 0 ∧ a ≠ v 0 ∧ b ≠ v 1 ∧ v 0 ≠ v 1 ∧ v 1 ≠ v 2 ∧ v 2 ≠ v 3 ∧
      v 3 ≠ 0 ∧ v 0 ≠ v 2 ∧ v 1 ≠ v 3 ∧ v 2 ≠ 0 ∧ v 3 ≠ 1) (hv0 : v 0 = 3) :
    ∃ c : Fin (2 * n) → Fin 4,
      (cycleGraph (2 * n)).IsRDynamicColoring 2 c ∧ ((gearEvenFinset n).image c).card = 4 := by
  have : NeZero (2 * n) := ⟨by omega⟩
  let p := 2 * n
  let f : ℕ → Fin 4 := fun t ↦ if t < p - 4 then ⟨t % 3, by omega⟩
    else if h : t - (p - 4) < 4 then v ⟨t - (p - 4), h⟩ else 0
  have hlt : ∀ {t}, t < p - 4 → f t = ⟨t % 3, by omega⟩ := fun ht ↦ by simp [f, ht]
  have htl (k : Fin 4) : f (p - 4 + k.val) = v k := by
    simp [f, show ¬ p - 4 + k.val < p - 4 by omega]
  have hp4 : f (p - 4) = v 0 := by simpa using htl 0
  have hp3 : f (p - 3) = v 1 := by simpa [show p - 3 = p - 4 + 1 by omega] using htl 1
  have hp2 : f (p - 2) = v 2 := by simpa [show p - 2 = p - 4 + 2 by omega] using htl 2
  have hp1 : f (p - 1) = v 3 := by simpa [show p - 1 = p - 4 + 3 by omega] using htl 3
  have fp6 : f (p - 6) = a := (hlt (by omega)).trans (Fin.ext ha)
  have fp5 : f (p - 5) = b := (hlt (by omega)).trans (Fin.ext hb)
  rcases hok with ⟨hb0, ha0, hb1, h01, h12, h23, h3z, h02, h13, h2z, h3o⟩
  refine ⟨fun i ↦ f i.val, cycleGraph_isRDynamicColoring_of_nat (by omega) f ?_
    (by rw [hp1, hlt (by omega)]; exact h3z) ?_
    (by rw [hp2, hlt (by omega)]; exact h2z) (by rw [hp1, hlt (by omega)]; exact h3o), ?_⟩
  · intro t ht; rcases lt_or_ge t (p - 5) with h | h
    · rw [hlt (by omega), hlt (by omega)]; simp [Fin.ext_iff]; omega
    · rcases (by omega : t = p - 5 ∨ t = p - 4 ∨ t = p - 3 ∨ t = p - 2) with
        rfl | rfl | rfl | rfl
      · rw [fp5, show p - 5 + 1 = p - 4 by omega, hp4]; exact hb0
      · rw [hp4, show p - 4 + 1 = p - 3 by omega, hp3]; exact h01
      · rw [hp3, show p - 3 + 1 = p - 2 by omega, hp2]; exact h12
      · rw [hp2, show p - 2 + 1 = p - 1 by omega, hp1]; exact h23
  · intro t ht; rcases lt_or_ge t (p - 6) with h | h
    · rw [hlt (by omega), hlt (by omega)]; simp [Fin.ext_iff]; omega
    · rcases (by omega : t = p - 6 ∨ t = p - 5 ∨ t = p - 4 ∨ t = p - 3) with
        rfl | rfl | rfl | rfl
      · rw [fp6, show p - 6 + 2 = p - 4 by omega, hp4]; exact ha0
      · rw [fp5, show p - 5 + 2 = p - 3 by omega, hp3]; exact hb1
      · rw [hp4, show p - 4 + 2 = p - 2 by omega, hp2]; exact h02
      · rw [hp3, show p - 3 + 2 = p - 1 by omega, hp1]; exact h13
  · have huniv : (gearEvenFinset n).image (fun i : Fin (2 * n) ↦ f i.val) = Finset.univ := by
      ext x; simp only [Finset.mem_image, mem_gearEvenFinset, Finset.mem_univ, iff_true]
      fin_cases x
      · exact ⟨⟨0, by omega⟩, by simp, by simpa using hlt (t := 0) (by dsimp [p]; omega)⟩
      · exact ⟨⟨4, by omega⟩, by simp, by simpa using hlt (t := 4) (by dsimp [p]; omega)⟩
      · exact ⟨⟨2, by omega⟩, by simp, by simpa using hlt (t := 2) (by dsimp [p]; omega)⟩
      · exact ⟨⟨p - 4, by dsimp [p]; omega⟩, by dsimp [p]; omega, by simpa using hp4.trans hv0⟩
    rw [huniv, Finset.card_univ, Fintype.card_fin]

private lemma exists_cycleGraph_two_mul_coloring {n : ℕ} (hn : 3 ≤ n) :
    ∃ (m : ℕ) (c : Fin (2 * n) → Fin m), m = (if 3 ∣ n then 3 else 4) ∧ m ≤ n ∧
      (cycleGraph (2 * n)).IsRDynamicColoring 2 c ∧ ((gearEvenFinset n).image c).card = m := by
  by_cases hdvd : 3 ∣ n
  · have : NeZero (2 * n) := ⟨by omega⟩
    let c : Fin (2 * n) → Fin 3 := fun i ↦ ⟨i.val % 3, Nat.mod_lt _ (by omega)⟩
    refine ⟨3, c, by simp [hdvd], hn, cycleGraph_isRDynamicColoring_of_nat (by omega)
      (fun t ↦ ⟨t % 3, by omega⟩) (fun t _ ↦ by simp [Fin.ext_iff]; omega)
      (by simp [Fin.ext_iff]; omega) (fun t _ ↦ by simp [Fin.ext_iff]; omega)
      (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega), ?_⟩
    rw [show (gearEvenFinset n).image c = Finset.univ by
        ext x; simp only [Finset.mem_image, mem_gearEvenFinset, Finset.mem_univ, iff_true]
        fin_cases x <;> [exact ⟨⟨0, by omega⟩, by simp, rfl⟩;
          exact ⟨⟨4, by omega⟩, by simp, by simp [c]⟩;
          exact ⟨⟨2, by omega⟩, by simp, by simp [c]⟩],
      Finset.card_univ, Fintype.card_fin]
  · obtain ⟨c, hc, hcard⟩ : ∃ c : Fin (2 * n) → Fin 4,
        (cycleGraph (2 * n)).IsRDynamicColoring 2 c ∧ ((gearEvenFinset n).image c).card = 4 := by
      by_cases hn4 : n = 4
      · subst hn4
        exact ⟨![0, 2, 1, 3, 2, 0, 3, 1], cycleGraph_isRDynamicColoring_of_step (by omega)
          (![0, 2, 1, 3, 2, 0, 3, 1] : Fin 8 → Fin 4) (by decide) (by decide), by decide⟩
      · rcases (by omega : (2 * n) % 3 = 1 ∨ (2 * n) % 3 = 2) with hp1 | hp2
        · exact mod3Tail4_spec (by omega) (a := 1) (b := 2) ![3, 0, 1, 2]
            (by omega) (by omega) (by decide) rfl
        · exact mod3Tail4_spec (by omega) (a := 2) (b := 0) ![3, 1, 2, 3]
            (by omega) (by omega) (by decide) rfl
    have hn4 : 4 ≤ n := by have hne3 : n ≠ 3 := by { rintro rfl; exact hdvd (by decide) }; omega
    exact ⟨4, c, by simp [hdvd], hn4, hc, hcard⟩

private lemma condChromaticNumber_cycleGraph_two_mul {n : ℕ} (hn : 3 ≤ n) :
    condChromaticNumber (cycleGraph (2 * n)) 2 = if 3 ∣ n then 3 else 4 := by
  have : NeZero (2 * n) := ⟨by omega⟩
  rw [condChromaticNumber_eq_rDynamicChromaticNumber (by omega),
    rDynamicChromaticNumber_cycleGraph (by omega) le_rfl]
  have hdvd : 3 ∣ 2 * n ↔ 3 ∣ n :=
    ⟨fun h ↦ Nat.Coprime.dvd_of_dvd_mul_left (by decide) h, fun h ↦ dvd_mul_of_dvd_right h 2⟩
  simp [show 2 * n ≠ 5 by omega, hdvd]

/-- For `3 ≤ n`, `χ_3(G_n) = χ_2(C_{2n}) + 1`. -/
theorem thm7_r_eq_three {n : ℕ} (hn : 3 ≤ n) :
    condChromaticNumber (gearGraph n) 3 = condChromaticNumber (cycleGraph (2 * n)) 2 + 1 := by
  have : NeZero (2 * n) := ⟨by omega⟩
  refine le_antisymm ?_ (condChromaticNumber_add_one_le (by omega) (by omega)
    (fun k hk ↦ rDynamicColorable_cycleGraph_of_gearGraph_three hn hk))
  obtain ⟨m, c, hm, _, hc, hcard⟩ := exists_cycleGraph_two_mul_coloring hn
  have hm3 : 3 ≤ m := by split_ifs at hm <;> omega
  have hg := gearGraph_rDynamicColorable_of_cycle (r := 3) hn c hc (by rw [hcard]; omega)
  rw [condChromaticNumber_cycleGraph_two_mul hn]
  refine ((condChromaticNumber_le_iff_rDynamic (by omega)).mpr hg).trans_eq ?_
  by_cases hdvd : 3 ∣ n <;> simp only [hdvd, ↓reduceIte] at hm ⊢ <;> subst hm <;> norm_cast

/-- For `3 ≤ n` and `4 ≤ r`, `χ_r(G_n) = min r Δ(G_n) + 1`. -/
theorem thm7_four_le_r {n r : ℕ} (hn : 3 ≤ n) (hr : 4 ≤ r) :
    condChromaticNumber (gearGraph n) r = min r (gearGraph n).maxDegree + 1 := by
  rw [maxDegree_gearGraph hn]
  refine le_antisymm ?_ ?_
  · set L := min r n
    obtain ⟨m, c₀, hm, hmn, hc₀, hcard₀⟩ := exists_cycleGraph_two_mul_coloring hn
    have hmL : m ≤ L := by simp only [L]; split_ifs at hm <;> omega
    obtain ⟨c, hc, hcard⟩ := exists_rDynamicColoring_of_le (L := L) hc₀ hcard₀ hmL
      (by rw [card_gearEvenFinset]; simp [L])
    exact ((condChromaticNumber_le_iff_rDynamic (by omega)).mpr
      (gearGraph_rDynamicColorable_of_cycle hn c hc (by rw [hcard]))).trans_eq (by norm_cast)
  · rw [condChromaticNumber_eq_rDynamicChromaticNumber (by omega)]
    simpa [maxDegree_gearGraph hn] using
      min_maxDegree_add_one_le_rDynamicChromaticNumber (gearGraph n) r

/-- Piecewise formula for the `r`-th order conditional chromatic number of the `n`-gear `G_n`
for `3 ≤ n` and `2 ≤ r`. -/
theorem thm7 {n r : ℕ} (hn : 3 ≤ n) (hr : 2 ≤ r) :
    condChromaticNumber (gearGraph n) r =
      if r = 2 then 4
      else if r = 3 then condChromaticNumber (cycleGraph (2 * n)) 2 + 1
      else min r (gearGraph n).maxDegree + 1 := by
  split_ifs with h2 h3
  · subst h2; exact thm7_r_eq_two hn
  · subst h3; exact thm7_r_eq_three hn
  · exact thm7_four_le_r hn (by omega)

end GearGraphColoring

end Papers.arxiv_1106_3456
