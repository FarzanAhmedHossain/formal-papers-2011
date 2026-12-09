# Well-quasi-ordering Aronszajn lines

> This formalization is of the published version of the paper (DOI `10.4064/fm213-3-1`) — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Carlos Martinez-Ranero, *Well-quasi-ordering Aronszajn lines*,
*Fundamenta Mathematicae* 213 (2011), 197–211 (DOI: https://doi.org/10.4064/fm213-3-1),
cited below as [MR].

## Source & Attribution

- **Title**: *Well-quasi-ordering Aronszajn lines*
- **Author(s)**: Carlos Martinez-Ranero
- **Copyright**: The article PDF carries the notice "© Instytut Matematyczny PAN, 2011". The
  IMPAN article page states "Free download under CC-BY license" without naming a version; the
  version used for this package is CC BY 4.0.
- **Source**: DOI: https://doi.org/10.4064/fm213-3-1; *Fundamenta Mathematicae* 213(3) (2011),
  197–211, Instytut Matematyczny PAN
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and this `README.md` are an
  AI-generated mathematical formalization, written under human direction, adapted from the
  published article: statements and proofs were translated into Lean 4, some arguments were
  repaired or replaced (see Formalization Notes). No endorsement by or affiliation with the
  original author or copyright holder is implied.

The Lean 4 code is licensed under Apache-2.0 (see [`LICENSE`](LICENSE)).

## Overview

[MR] proves that under the Proper Forcing Axiom (PFA) the class of Aronszajn lines is
well-quasi-ordered (Theorem 1.2) and indeed better-quasi-ordered (Theorem 4.8) by embeddability.
The proof fixes a Countryman line `C`, builds a hierarchy `𝒜^α` (`α < ω₂`) of "fragmented"
Aronszajn lines from `C`- and `C*`-indexed sums, shows each level is bqo (Lemma 4.7), shows
that every Aronszajn line into which Moore's universal line `η_C` does not embed lies in some
level (Theorem 4.5), and puts `η_C` on top.

This package formalizes that argument completely under the standard Lean axioms (see
`status.axioms` in [`formalization.yaml`](formalization.yaml)), with **three explicit
hypotheses** for the results of J. T. Moore that [MR] cites without proof:

| Hypothesis (`Hypotheses.lean`) | Statement (each includes its own forcing-axiom antecedent) | Source |
| :--- | :--- | :--- |
| `MooreMinimality` | `MA(ℵ₁)` ⇒ every Countryman line embeds into each of its uncountable suborders | Moore, Michigan Math. J. 55 (2007), Thm 1.6; [MR] Fact 3.10 |
| `MooreUniversality` | `PFA` ⇒ for every Countryman `C`, every Aronszajn line embeds into `η_C` | Moore, Math. Res. Lett. 16 (2009), Thm 1.2; [MR] Thm 1.4 |
| `MooreDichotomy` | `PFA` ⇒ every Aronszajn line `A` is bi-embeddable with `η_C`, or has a nonempty interval bi-embeddable with `C` or `C*` | Moore 2009, Prop. 6.1; [MR] Thm 3.12 |

The headline theorems take exactly `(hPFA : Forcing.ProperForcingAxiom.{u})
(hMin : MooreMinimality.{u}) (hUniv : MooreUniversality.{u}) (hDich : MooreDichotomy.{u})`.
The existence of a Countryman line (Shelah), which [MR] also cites, is **proved** here in ZFC.

## Module Structure

All modules are in `Papers/martinez_ranero_wqo_aronszajn_lines_2011/`, namespace
`Papers.martinez_ranero_wqo_aronszajn_lines_2011`.

- `Embedding.lean`: bi-embeddability `Equi` and embedding lemmas for lexicographic sums,
  sigma-sums and products, extending PaperLib's `Emb`.
- `ALineBasic.lean`: `ω₁` facts; closure properties of "Aronszajn line or countable"; Aronszajn
  lines are not σ-scattered, contain `ℚ`, and have cardinality `ℵ₁`.
- `Countryman.lean`: Countryman lines (`IsCountryman`), closure properties, `C ⋠ C*`, the
  lexicographic square, `C ×ₗ ℚ`.
- `CountrymanExistence.lean`: ZFC construction of a Countryman line from a coherent
  finite-to-one sequence (`CountrymanLine`, `exists_isCountryman`), and a densely ordered one
  (`DenseCountrymanLine`).
- `MooreLine.lean`: Moore's lines `ζ_C`, `η_C` (`MooreEta`); `C, C* ⪯ η_C`; `η_C` is an
  Aronszajn line; dependence on `C` only up to `≡` and reversal.
- `Hypotheses.lean`: the three hypotheses and their direct consequences ([MR] Facts 3.10, 3.11,
  Theorems 1.3, 1.4, 3.12).
- `SumTools.lean`, `Hierarchy.lean`, `Setup.lean`: sum manipulations; the hierarchy `Lvl`
  (repaired Definition 4.4), [MR]'s literal `OrigLvl`, rank; the standing hypothesis `HypC C`.
- `Lemma47Defs.lean`, `Lemma47.lean`: the lines `D^±_α` (`DD`) and [MR] Lemma 4.7.
- `LvlALine.lean`, `InH.lean`: levels consist of Aronszajn lines or countable lines; the union
  `⋃_{α<ω₂} 𝒜^α` (`InH`) and its closure under sums.
- `Thm45.lean`: fragmented lines (Definition 4.1) and [MR] Theorem 4.5.
- `BQOTools.lean`, `LevelBQO.lean`: a rank lemma for bqo; each level and their union are bqo.
- `LiteralClass.lean`: the literal class `𝒜` of [MR] §1 (`IsLiteralA`) and transfer of bqo to it.
- `Theorem48.lean`: `IsAleph1Dense` (Definition 3.7), [MR] Lemma 4.7 as stated, and Theorem 4.8
  relative to a given densely ordered Countryman line.
- `Main.lean`: the headline theorems.
- `Witnesses.lean`: non-vacuity witnesses.

## Formalized Results

| [MR] item | Lean declaration(s) |
| :--- | :--- |
| Theorem 1.2 (PFA): Aronszajn lines are wqo | `theorem_1_2`, `theorem_1_2_seq`; literal class: `theorem_1_2_literal` |
| Theorem 4.8 (PFA): Aronszajn lines are bqo | `theorem_4_8`; literal class: `theorem_4_8_literal`; relative to a given `C`: `theorem_4_8_of_isCountryman` |
| §1: Aronszajn line, literal class `𝒜` | `Order.IsAronszajnLine` (PaperLib), `IsLiteralA`, `isLiteralA_iff` |
| §1: existence of Countryman lines (Shelah, cited) | `exists_isCountryman`, `isCountryman_countrymanLine`, `isCountryman_denseCountrymanLine` (proved) |
| Theorem 1.3 (Moore's basis theorem for A-lines, PFA) | `theorem_1_3` (derived from `MooreDichotomy`) |
| Theorem 1.4 (Moore, PFA): `η_C` is universal | `theorem_1_4`, `MooreEta.isGreatest` |
| Definition 3.7: `ℵ₁`-dense line | `IsAleph1Dense`, `IsAleph1Dense.denselyOrdered` |
| Fact 3.10 ([MR] cites Todorčević, *Walks*; MA): Countryman lines are minimal | `fact_3_10`, `fact_3_10_of_pfa`, `IsCountryman.equi_of_orderEmbedding` |
| Fact 3.11 (MA): `C ≡ C × C` | `fact_3_11`, `fact_3_11_of_pfa` |
| Theorem 3.12 (Moore, PFA): dichotomy | `theorem_3_12` |
| Definition of `η_C` (§1, after Theorem 1.4) | `MooreZeta`, `MooreEta`, `IsCountryman.isAronszajnLine_mooreEta` |
| Definition 4.1: fragmented Aronszajn lines `𝒜_F` | `IsFragmented` |
| Definition 4.4: the hierarchy `𝒜^α` | `Lvl` (repaired), `OrigLvl` (literal), `origLvl_lvl` |
| Definition 4.6: rank | `rank`, `rank_mono` |
| Lemma 4.7 | `lemma_4_7`; parts: `lemma47_one`, `lemma47_two`, `lemma47_three`, `DD_incomparable`, `DD_rank`, `DD_isAronszajnLine` |
| Theorem 4.5 (PFA): `𝒜_F = ⋃_{α<ω₂} 𝒜^α` | `theorem_4_5`, `isFragmented_iff_inH`; literal hierarchy, one inclusion: `isFragmented_of_origLvl` |
| §4: each level, and their union, is bqo | `lvl_bqo`, `inH_bqo`, `isBQO_isFragmented` |
| Non-vacuity witnesses | `nonempty_aronszajnLine`, `exists_incomparable_aronszajnLines`, `isLiteralA_denseCountrymanLine`, `isLiteralA_rat`, `denseCountrymanLine_binders`, `isAronszajnLine_mooreEta_denseCountrymanLine`, `isFragmented_self`, `not_isFragmented_mooreEta`, `lvl_zero_self` |

## Formalization Notes

### Hypotheses and set-theoretic inputs

1. **Three cited results are explicit hypotheses.** `MooreMinimality`, `MooreUniversality` and
   `MooreDichotomy` are `Prop`-valued definitions whose bodies are the cited statements,
   *including* their forcing-axiom antecedents, so each is a ZFC statement that Moore proved or
   stated. They are hypotheses rather than axioms for two reasons. Repository rules allow
   published theorems to be assumed only as `megatheorem`s in the shared library `PaperLib`, and
   the maintainers declined these as standalone `PaperLib` additions. In addition,
   `MooreDichotomy` (Moore 2009, Proposition 6.1) appears in that paper's concluding remarks
   without proof, and as printed its first alternative reads "bi-embeddable with C" where `η_C`
   is meant: the printed version is false, since `η_C` itself is an Aronszajn line that is not
   bi-embeddable with `C` (`C* ⪯ η_C` but `C* ⋠ C`), every interval of `η_C` with at least two
   points contains a copy of `η_C` (hence of `C*`), and an interval bi-embeddable with `C` is
   uncountable. The hypothesis states the corrected version, which is what [MR] Theorem 3.12 uses.
   Each labelled result takes only the hypotheses its proof uses.
2. **Derived, not assumed.** [MR] Theorem 1.3 (Moore's basis theorem, for Aronszajn lines) is
   derived from `MooreDichotomy` and `C ⪯ η_C`; "under PFA every Countryman line is
   bi-embeddable with `C` or `C*`" is derived from it and minimality
   (`IsCountryman.equi_or_equi_orderDual`); PFA ⇒ MA(ℵ₁) is PaperLib's
   `Forcing.ProperForcingAxiom.martinsAxiom_aleph_one`. Theorem 1.3 is a published theorem
   (Moore 2006), but here it is obtained from `MooreDichotomy`, which Moore stated without proof;
   deriving it this way avoids a fourth hypothesis.
3. **Countryman lines exist (proved).** [MR] cites Shelah for the existence of a Countryman
   line. `CountrymanExistence.lean` proves it in ZFC via a coherent finite-to-one sequence
   `e_α : α → ℕ` (`α < ω₁`, in the style of Todorčević), ordering the set `{e_α}`
   lexicographically; the Countryman property is proved directly by a finite-signature argument.
   The construction uses only finite-to-one (not injective) maps, and the line is the set of top
   nodes, not the whole tree.
4. **What cannot be witnessed.** `PFA` is independent of ZFC, and the three hypotheses are
   results Moore proved (or, for `MooreDichotomy`, stated without proof), whose proofs are not
   formalized, so the headline binders cannot be instantiated inside Lean. `Witnesses.lean` shows in ZFC that everything else is non-vacuous:
   Aronszajn lines exist (two of them incomparable), the literal class has countable and
   uncountable members, the structural binders `IsCountryman C` and `[DenselyOrdered C]` of
   Lemma 4.7 and Theorem 4.5 are jointly satisfiable (`denseCountrymanLine_binders`),
   `η_C` is a non-fragmented Aronszajn line and `C` is a fragmented one in level 0.
5. **Universe convention.** `Cardinal.MartinsAxiom (ℵ₁ : Cardinal.{u})` and
   `Forcing.ProperForcingAxiom.{u}` quantify over forcing notions in `Type u`, and the linear
   orders are in the same `Type u`.

### Definitions and readings

6. **Aronszajn lines are uncountable.** The headline theorems use PaperLib's
   `Order.IsAronszajnLine`: uncountable, no `ω₁`, no `ω₁*`, no uncountable suborder of real
   type. [MR] §1 does not require uncountability; its literal class is `IsLiteralA`, shown equal
   to "Aronszajn line or countable" (`isLiteralA_iff`). The `_literal` theorems cover it (its
   countable members are handled by Laver's theorem).
7. **"Separable".** [MR]'s "separable suborder" is read as "suborder of real type" (embeds into
   `ℝ`) in both carriers. The equivalence of this reading with topological separability in the
   order topology is classical but not formalized.
8. **Better-quasi-order.** `Descriptive.IsBetterQuasiOrder` / `IsBQO` from PaperLib are stated
   with locally constant (open-fibre) maps on `[ℕ]^ω`; [MR] Definition 2.6 uses Borel maps.
   The equivalence of these definitions (via Galvin–Prikry) is classical; PaperLib proves its
   Borel form only for countable index types, so the general equivalence is not formalized.
9. **Bi-embeddability and Aronszajn-line lemmas are paper-local** (`Embedding.lean`,
   `ALineBasic.lean`), since the corresponding `PaperLib` additions were not merged.

### Repairs and deviations from [MR]

10. **Definition 4.4 repaired.** With the literal definition, `𝒜^α` is not closed under
    suborders. For example, nonempty countable suborders lie in no level, and the proofs of
    Lemma 4.7(3) and Theorem 4.8 decompose lines into sums whose pieces may be countable. The
    remark after Definition 4.6 (rank is monotone under `⪯`, for `A, B ∈ 𝒜_F`) is used without
    proof, and its literal truth is not settled here. The formalization uses `Lvl`: level 0 is "`⪯ C` or `⪯ C*`", and sums are taken up to `⪯`. The literal hierarchy
    `OrigLvl` embeds in it under PFA (`origLvl_lvl`); the converse is not formalized.
    Theorem 4.5 is proved for `Lvl` (restricted to Aronszajn lines); for `OrigLvl` only the
    inclusion `𝒜^α ⊆ 𝒜_F` is proved (`isFragmented_of_origLvl`).
11. **`D^±_α` defined uniformly** as a labelled sum over `B × (B × ℕ)` by transfinite recursion.
    It agrees with [MR]'s definition up to `≡` at `0` and at successors (`DD_succ_equi`); at
    limits it replaces the "dense partition of `C` into `cf(α)` pieces". Incomparability of
    `D^+_α` and `D^-_α` is proved directly.
12. **Lemma 4.7(3) in the strict form.** [MR] states `A ≺ D^±_α` but its proof gives only
    `⪯`; the strict form is proved.
13. **Lemma 4.7: the MA(ℵ₁) label is corrected, and only density of `C` is used.** [MR] states
    Lemma 4.7 under MA(ℵ₁) for an `ℵ₁`-dense `C`. For the literal Definition 4.4 that label is
    insufficient: clause (3) at `α = 0` asserts that every Countryman line is `≡ C` or `≡ C*`,
    which is consistently false under MA(ℵ₁) alone (Moore–Todorčević 2026, Polymeris 2026,
    correcting Moore 2009 Thm 1.1 and *Walks* 2.1.13) and holds under PFA
    (`IsCountryman.equi_or_equi_orderDual`). For the repaired hierarchy, MA(ℵ₁) +
    `MooreMinimality` suffice, as [MR] labels it, and that is what `lemma_4_7` proves.
    References: J. T. Moore and S. Todorčević, *Forcing axioms and the structure theory of
    Aronszajn trees*, arXiv:2610.05574 (2026), Thm 4.3(2) and Remark 4.4; L. Polymeris,
    *Countryman basis and club-isomorphisms under MA(ω₁)*, arXiv:2610.05582 (2026), Thm A.
    `lemma_4_7` and `theorem_4_5` assume `[DenselyOrdered C]`, which every `ℵ₁`-dense line
    satisfies (`IsAleph1Dense.denselyOrdered`); the headline uses `DenseCountrymanLine`
    (`CountrymanLine ×ₗ ℚ`). "Every Countryman line has an `ℵ₁`-dense Countryman suborder" is
    not formalized and nothing needs it, so no `IsAleph1Dense` witness is given.
14. **Facts 3.10 and 3.11** are stated for every Countryman line, not only the fixed `C`.
    **Fact 3.9 is not needed**: Fact 3.11 is proved from minimality and the fact that `C ×ₗ C`
    is Countryman; the uses of Fact 3.9 and of dense partitions in §4 are replaced by
    `emb_sigma_of_gaps`, `convex_hit` and `exists_regroup`.
15. **Theorem 4.5 by a single condensation** (`HRel`: `x ∼ y` iff `[x, y] ∈ ⋃_{α<ω₂} 𝒜^α`)
    instead of the transfinite condensation and C-rank of Definition 4.2 / Theorem 4.3, which
    are not formalized; only the bound `α < ω₂` is proved, not "C-rank + 2". [MR] (before
    Definition 4.2) states that every partition of a fragmented Aronszajn line into convex pieces
    is a fragmented Aronszajn line. With Aronszajn lines read as uncountable (note 6), this has a
    gap: [MR] does not check that the partition (the line whose points are the pieces) is
    uncountable. Under [MR]'s literal class a countable partition is an A-line, so there the
    claim holds. The formalization uses instead that an uncountable set of representatives is an
    Aronszajn line.
16. **Facts used without proof in [MR] are proved**: `#A = ℵ₁` for Aronszajn lines
    (`IsAronszajnLine.mk_eq_aleph_one`) and regularity of `ℵ₂` (made explicit in `InH.sigma`).
17. **Galvin–Prikry replaced.** The bqo arguments use `IsBQO.sum`, `isBQO_of_finite` and a rank
    lemma `isBQO_of_rank`; one argument covers `α = 0`, successors and limits. [MR]'s unstated
    rank comparison is `emb_of_rank_lt`.
18. **Final assembly written out.** [MR] leaves implicit the passage from "each `𝒜^α` is bqo" to
    Theorem 4.8. Here an Aronszajn line either contains `η_C` (and is then `≡ η_C` by
    universality) or is fragmented and lies in `⋃_{α<ω₂} 𝒜^α`, which is bqo; the disjoint sum
    of two bqos is bqo.
19. **Background facts not formalized**: Facts 3.3 and 3.6 (partition trees), Theorem 1.1
    (Baumgartner), and the Abraham–Shelah results quoted in §1; none is used by the proofs.
20. **Laver's theorem** (σ-scattered orders, with bqo labels, are bqo) is used through its proof
    in PaperLib (module `PaperLib.Order.LinearOrder.Laver.Theorem`, namespace
    `PaperLib.Order.Laver`), not assumed.
