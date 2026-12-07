# Non-Uniform Cellular Automata: Classes, Dynamics, and Decidability (`arXiv:1107.5228v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Non-Uniform Cellular Automata: classes, dynamics, and decidability* by Alberto Dennunzio, Enrico Formenti, and Julien Provillard (`arXiv:1107.5228v1`).

## Formalization Scope

All definitions, constructions, lemmas, propositions, theorems, and examples in the compiled preprint (`latajou.tex`) are formalized inside `namespace Papers.arxiv_1107_5228` and verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`). No external megatheorems, unproved conjecture hypotheses, or `sorry` placeholders are used. Two minor source discrepancies (`r = 0` in the strongly `r`-blocking characterization and the period-$2$ parity example in Section 3) are documented with formal counterexamples and adjusted formulations in `## Formalization Notes`.

## Module Map

| Module | Paper Section | Key Formalized Content |
|:--- |:--- |:--- |
| `Papers/arxiv_1107_5228/Basic.lean` | Sections 2–3 | Cantor ultrametric `cantorMetricSpace` on `ℤ → A`, clopen cylinders, `a`-finite configurations `IsAFinite`, `LocalRule`, `caGlobalRule`, `wordRule`, `NonUniformCA`, Curtis–Hedlund–Lyndon-style continuity characterization `continuous_iff_exists_nonUniformCA` for `ν-CA`, and structural/global classes `CA`, `dν-CA`, `pν-CA`, `rν-CA`, `ν-CA`. |
| `Papers/arxiv_1107_5228/HierarchyReductions.lean` | Section 3 | Inclusions and strictness `CA ⊊ dν-CA ⊊ pν-CA ⊊ rν-CA ⊊ ν-CA` (`classHierarchy_strict`, `classHierarchy_strict_of_nontrivial`), separating witnesses (`exSec2_1`, `exSec2_2`, `exSec2_3_paper`, `exSec2_3_repaired`, `exSec2_4`), radius-`1` topological conjugacy (`rnuCA_topologicallyConjugate_radiusOne`), period-`1`/radius-`1` conjugacy for `pν-CA` (`pnuCA_topologicallyConjugate_periodOne_radiusOne`), and subsystem embedding of `rν-CA` into `CA` (`rnuCA_subsystem_of_CA`). |
| `Papers/arxiv_1107_5228/DynamicsDefs.lean` | Sections 2 & 6 | Periodic and ultimately periodic points (`IsPeriodicPt`, `IsUltimatelyPeriodicPt`, `IsUltimatelyPeriodic`), equicontinuity points, `IsEquicontinuous`, `IsAlmostEquicontinuous`, Baire-space relationships with sensitivity and positive expansivity, and `IsBlockingWord` / `IsStronglyBlockingWord`. |
| `Papers/arxiv_1107_5228/Counterexamples.lean` | Section 4 | Failure in `dν-CA` and `pν-CA` of six classical `CA` properties `PropertyP1`–`PropertyP6` (`P1`: density of ultimately periodic points; `P2`: surjectivity iff injectivity on `a`-finite configurations; `P3`: surjectivity iff every configuration has finitely many pre-images; `P4`: positive expansivity implies topological transitivity; `P5`: positive expansivity implies surjectivity; `P6`: injectivity implies surjectivity), summarized in `section4_counterexamples_summary`. |
| `Papers/arxiv_1107_5228/DeBruijnSurjectivity.lean` | Section 5 | Extended De Bruijn graph `deBruijnGraph` (`G`), language characterization `surjective_iff_deBruijnGraph_recognizes` (`L(G) = (A × {0})^* (A × {1})^*`), subset-construction length bounds, and constructive decision procedure `decidable_surjective_pnuCA_periodOne`. |
| `Papers/arxiv_1107_5228/InjectivityDecidability.lean` | Section 5 | Product graph `productGraph` (`P`), strongly connected component reduction `reducedProductGraph` (`D`), language characterization `injective_iff_reducedProductGraph_subset_zeros` (`L(D) ⊆ 0^*`), and constructive decision procedures `decidable_injective_pnuCA_periodOne`, `decidable_surjective_pnuCA`, and `decidable_injective_pnuCA`. |
| `Papers/arxiv_1107_5228/StructuralImplications.lean` | Section 5.1 | Hedlund's 1D diamond lemma (`exists_diamond_of_not_surjective_caGlobalRule`), surjectivity of asymptotic `CA` rules from surjectivity or `a`-finite injectivity of a period-`1` `pν-CA` (`pnuCA_periodOne_default_surjective_of_surjective`, `pnuCA_periodOne_default_surjective_of_injective_isAFinite`), and Garden-of-Eden / default-injectivity theorem for `dν-CA` (`dnuCA_default_injective_and_surjective_of_injective`). |
| `Papers/arxiv_1107_5228/StronglyBlocking.lean` | Section 6 | Rule `n`-compatibility (`IsNCompatible`), Kůrka's ultimate-periodicity characterization of equicontinuous `CA` (`ca_equicontinuous_iff_isUltimatelyPeriodic`), almost equicontinuity from blocking words, and two-wall shielding for strongly `s`-blocking words (`iterate_eq_ca_on_interior`). |
| `Papers/arxiv_1107_5228/DynamicsEquicontinuity.lean` | Section 6 | Almost equicontinuity and equicontinuity of `n`-compatible `rν-CA` perturbations (`almostEquicontinuous_of_isStronglyBlockingWord_of_isNCompatible`, `equicontinuous_of_ca_isEquicontinuous_of_isNCompatible`), and the three-way characterization `kurka_stronglyBlocking_dnuCA_tfae` (`0 < f.radius`) alongside `ca_equicontinuous_iff_forall_dnuCA_isUltimatelyPeriodic`. |
| `Papers/arxiv_1107_5228/BlockingExamples.lean` | Section 6.1 | First and third three-state examples (`exSec6_1_rule`, `exSec6_3_rule`, `exSec6_3`): an almost equicontinuous non-equicontinuous `CA` with blocking word `202`, and an almost equicontinuous non-equicontinuous `CA` whose single-site `dν-CA` perturbation becomes equicontinuous. |
| `Papers/arxiv_1107_5228/RewritingSystem.lean` | Section 6.1 | Second example (`exSec6_2`), a single-site `dν-CA` perturbation of `exSec6_1_rule`, together with finite-word evolution (`exSec6_2_regle3`) and the seven-rule prefix rewriting system (`exSec6_2_rewriting`). |
| `Papers/arxiv_1107_5228/SensitivePerturbation.lean` | Section 6.1 | Forbidden two-letter factor invariants (`exSec6_2_interdits`), asymptotic cell-`1` behavior on `u 0^∞` (`exSec6_2_sens1`) and `u 2^∞` (`exSec6_2_sens2`), sensitivity (`exSec6_2_isSensitiveWith`, `exSec6_2_isSensitive`), and non-almost-equicontinuity (`exSec6_2_not_isAlmostEquicontinuous`). |

## Formalization Notes

**Paper**: Alberto Dennunzio, Enrico Formenti, and Julien Provillard, *Non-Uniform Cellular Automata: classes, dynamics, and decidability*, `arXiv:1107.5228v1` (`latajou.tex`).

Two minor discrepancies in the compiled source are recorded below together with formal counterexamples and amended statements verified under standard Lean axioms in `namespace Papers.arxiv_1107_5228`.

### 1. Section 3, Third Example (`latajou.tex`, lines 509–520)

- **Source statement**: For the alphabet $A = \{0, 1\}$, the non-uniform cellular automaton $\mathcal{H} : A^{\mathbb{Z}} \to A^{\mathbb{Z}}$ defined by $\mathcal{H}(x)_i = 1$ if $i$ is even and $\mathcal{H}(x)_i = 0$ otherwise is remarked to be an $\mathrm{r}\nu\text{-CA}$ that is not a $\mathrm{p}\nu\text{-CA}$.
- **Note**: Because site parity $i \bmod 2$ has spatial period $2$ on both $(0, +\infty)$ and $(-\infty, 0)$ with constant local radius $0$, $\mathcal{H}$ satisfies the paper's definition of $\mathrm{p}\nu\text{-CA}$ (Definition 3.3, `latajou.tex`, lines 460–470) with cutoff $k = 0$, radius $r = 0$, and period $p = 2$.
- **Formal counterexample**: `Papers.arxiv_1107_5228.exSec2_3_paper` formalizes the parity rule on `Fin 2`, and `Papers.arxiv_1107_5228.exSec2_3_paper_isPNUCA` (`Papers/arxiv_1107_5228/HierarchyReductions.lean`) proves `IsPNUCA exSec2_3_paper` (hence `InPNUCA exSec2_3_paper.globalRule`).
- **Formalization**: Replacing the even-index indicator by the indicator of square indices $i = n^2$ ($n \in \mathbb{N}$), formalized as `Papers.arxiv_1107_5228.exSec2_3_repaired`, yields a radius-$0$ $\mathrm{r}\nu\text{-CA}$ (`exSec2_3_repaired_isRNUCA`) whose global map does not belong to $\mathrm{p}\nu\text{-CA}$ (`exSec2_3_repaired_not_inPNUCA`). Thus Proposition 3.1 itself remains valid and is proved via `exSec2_3_repaired` (`classHierarchy_strict` and `classHierarchy_strict_of_nontrivial`), preserving the strict inclusion $\mathrm{p}\nu\text{-CA} \subsetneq \mathrm{r}\nu\text{-CA}$.

### 2. Section 6, Theorem 6.1 (`latajou.tex`, lines 1018–1026)

- **Source statement**: For a cellular automaton $F$ of local rule $f$ and radius $r$, the following are stated to be equivalent without restricting $r$:
  1. $F$ is equicontinuous;
  2. there exists $k > 0$ such that every word $u \in A^k$ is strongly $r$-blocking for $F$;
  3. every $\mathrm{d}\nu\text{-CA}$ $H$ with default rule $f$ is ultimately periodic.
- **Note**: Section 3 explicitly uses radius $r = 0$ local rules (e.g., Examples 1–3, `latajou.tex`, lines 480–520), whereas Definition 6.2 of a strongly $s$-blocking word of length $l$ (`latajou.tex`, lines 1002–1012) requires $0 < s \le l$. When $r = 0$, no word can be strongly $0$-blocking, so condition (2) does not hold even when $F$ is equicontinuous and condition (3) holds.
- **Formal counterexample**: `Papers.arxiv_1107_5228.kurka_stronglyBlocking_radius_zero_counterexample` (`Papers/arxiv_1107_5228/DynamicsEquicontinuity.lean`) exhibits the radius-$0$ constant-$0$ local rule $f$ on `Fin 2`, proving `f.radius = 0`, `IsEquicontinuous (caGlobalRule f)`, ultimate periodicity of every $\mathrm{d}\nu\text{-CA}$ with default rule $f$, and `¬ ∃ k > 0, ∀ u : Fin k → Fin 2, IsStronglyBlockingWord f f.radius u`.
- **Formalization**: `Papers.arxiv_1107_5228.kurka_stronglyBlocking_dnuCA_tfae` proves the full three-way equivalence `(1) ↔ (2) ↔ (3)` under `0 < f.radius`, while `Papers.arxiv_1107_5228.ca_equicontinuous_iff_forall_dnuCA_isUltimatelyPeriodic` and `Papers.arxiv_1107_5228.equicontinuous_of_ca_isEquicontinuous_of_isNCompatible` prove `(1) ↔ (3)` and Theorem 6.3 unconditionally for all `f.radius : ℕ` (including `f.radius = 0`).

## Source & Attribution

- **Title**: *Non-Uniform Cellular Automata: classes, dynamics, and decidability*
- **Author(s)**: Alberto Dennunzio, Enrico Formenti, Julien Provillard
- **Copyright**: Copyright © 2011 Alberto Dennunzio, Enrico Formenti, Julien Provillard (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1107.5228 (`arXiv:1107.5228v1`); arXiv cs.FL (2011)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
