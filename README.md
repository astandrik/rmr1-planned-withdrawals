# Joint bounds for lifespan and survival in the RMR1 mouse study

Research software for Anton Standrik, [How many late-life days can planned withdrawals hide?](https://www.alphaxiv.org/abs/2612.rmr1-planned-withdrawals) (2026).

[Reproduce the results](REPRODUCE.md) · [Verification scope](VERIFICATION.md) · [Source records](SOURCES.md) · [Table guide](TABLES.md) · [Preprint DOI](https://doi.org/10.83249/e6mj-0954) · [Software DOI](https://doi.org/10.5281/zenodo.25727137)

Planned withdrawals can remove animals from the denominator of an entire survival plot. Given a registry with uncertain exit labels, which original-cohort mean days lived and survivor counts can occur together? This package constructs feasible histories and bounds for a specified cohort, calendar and reading of the graph. The comparison does not estimate a causal effect of rapamycin or establish a human longevity benefit.

## Run the checks

Use Python 3.11 or newer from the root of an extracted release. No network access is needed for the default check.

```sh
python3 -IB replay.py --manifest
```

This regenerates 22 tables from the derived ledger and curve coordinates, checks endpoint histories, and runs finite tests. The [full procedure](REPRODUCE.md) starts with five hash-pinned public source files and adds the image check, an independent R and SQLite calculation, and optional Lean 4.37.1 kernel replay. The archive includes no downloaded executables, original database or source images.

## What to inspect

* [Exact-count windows](src/singletons.py) and [literal enumeration](src/test_singletons.py). With fixed dates and the stated comparability condition, at most one extra precedence beyond ordinary and slack constraints suffices for all exact hits. [OneEdge](formal/OneEdge.lean) gives the event-level theorem. [SharpFamily](formal/SharpFamily.lean) supplies an example requiring the extra test for every terminal count of at least three.
* [Female arm contrast](tables/differences.csv) and [four control bounds](tables/four.csv). In the permissive calendar with at most 12 withdrawals per group and no minimum removal ranks, the primary retained-subset reading gives 46.44–125.06 days. Without curve readings the range is 9.80–162.40 days. The first two control inequalities conflict with ordinary Kaplan–Meier survival on the proposed roster. The 46.44-day bound is conditional and is derived separately from the one-edge theorem.
* [Conditional supports](tables/joint.csv) and [common profiles](tables/common.csv). A selection compatible with every submaximal survivor count can fail at the maximum. [Proof scope](VERIFICATION.md) separates mathematical arguments, 178 Lean declarations with their hypotheses, and computational checks on study data.
* [Объяснение на русском](EXACT-HITS-RU.md) · [Интерактивная страница](guide-ru.html). Download and extract the archive to open the HTML reader locally.

## Credit and terms

Anton Standrik directed the research, checked the proofs, results, code and figures and accepts responsibility. OpenAI GPT-6 in Codex and two GPT-6.3 Astra sessions in OpenResearch contributed substantially to the mathematics, computation, formalization, source analysis, figures, writing and review. See [full AI disclosure and attribution](NOTICE.md).

[MIT](LICENSE) covers the original software. The paper and third-party materials have separate terms. The data originate in the [LEV Foundation RMR1 study](SOURCES.md).

Cite the [paper](https://doi.org/10.83249/e6mj-0954) for the results and [software version 1.0.0](https://doi.org/10.5281/zenodo.25727137) for the computations. The [release archive](https://github.com/astandrik/rmr1-planned-withdrawals/releases/tag/v1.0.0) corresponds to tag v1.0.0. The [PDF checksum](paper.sha256) identifies the reviewed public text.
