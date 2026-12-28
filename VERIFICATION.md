# What has been checked

“Independent” below refers to the stated separation of programs and information. There is no independent human referee, new animal cohort or study-organizer validation in this package.

## Three levels of evidence

1. Finite arguments in the article cover the full count model, including ceilings that force a plateau, the common ordered selection, its extension criteria, the decision algorithm and reorderings. Exact-date statements require all exit dates fixed through the horizon. The flexible-date algorithm in the code assumes a common last available date.
2. A subset is formalized in Lean. It covers explicit implications on count paths and a conditional numerical certificate. It does not attest to the public data or the interpretation of a plotted line.
3. Computational checks use source-derived data, exhaustive small specifications and seeded stress cases. They can find mistakes in arguments or code. They cannot prove an unbounded statement by extrapolation. Several checks share coordinates, code or families of examples. Trial counts must not be added as independent observations.

## Lean inventory

| File | Count | Scope |
| --- | ---: | --- |
| [Exchange](formal/Exchange.lean) | 10 | Monotone paths with interval bands, coordinatewise join, clipping, existence of an allowed rank exchange at one column, walks fixing selected coordinates |
| [Bridge](formal/Bridge.lean) | 7 | Connected sets of residual closures, common completed profile for neighboring masks, connectivity below maximal survival |
| [Envelope](formal/Envelope.lean) | 8 | Trimming the endpoint, extremal daily bounds under supplied extremal paths, integer interpolation of totals |
| [Components](formal/Components.lean) | 3 | Characterization of top components for integer weights and positive room on each occupied column |
| [Certificate](formal/Certificate.lean) | 6 | Prefix budget, feasible extremal count curve, fixed compressed ledger area and the inequalities giving 2,322 and 800 aggregate days |
| [Priority](formal/Priority.lean) | 5 | Conditional exclusion of a second rise and validity of the full shifted tail in the nonlinear priority proof |
| [FirstSmaller](formal/FirstSmaller.lean) | 10 | Derive the two priority history conditions from a complete ordered slack trace and the first later smaller rank |
| [Singleton](formal/Singleton.lean) | 18 | Pasting, consecutive occupied days, preservation of bands and capacities, location of the only possible missed hit |
| [LastArrow](formal/LastArrow.lean) | 8 | Last candidate and threshold trigger, uniqueness at each level and equivalence for a given walk |
| [Hits](formal/Hits.lean) | 5 | Compile a finite list of bounded exact hits into unary endpoints and no-skip ceilings. The equivalence includes shifted rows |
| [Fixed](formal/Fixed.lean) | 7 | Transport label pairs between walks on the same events, and inject the unfiltered pairs into the levels 1 to k−2 |
| [OneEdge](formal/OneEdge.lean) | 6 | The minimum guarded rank suffices. The selected relation has at most one ordered pair. Its test plus slack agrees with every shifted-row check |
| [Sharp](formal/Sharp.lean) | 11 | Six-record example, genuine covers, endpoints, one accepting and one failing slack word, and the selected edge |
| [SharpFamily](formal/SharpFamily.lean) | 12 | Every k ≥ 3 by padding only the horizon. Grading, common labels, extremality, both words and strict separation |
| [Orders](formal/Orders.lean) | 18 | Exact shift test, persistence of bad columns, least enabled rank and direct insertion |
| [Swap](formal/Swap.lean) | 6 | Newly blocked priority move and its adjacent repair under strict progress |
| [Normalize](formal/Normalize.lean) | 12 | Greedy equivalence and measured paths, using successful endpoints for every edit |
| [Slack](formal/Slack.lean) | 5 | From any complete slack word to minimum slack priority, and from exact success to slack at a minimum initial row |
| [Decision](formal/Decision.lean) | 10 | Derive the schedule hypotheses from a board, convert a slack-priority word into a successful word, and prove the two existence statements equivalent |
| [Flat](formal/Flat.lean) | 11 | Explicit seven-row board, validity of the frame, lack of strict progress, and two solutions separated in the swap graph |

The 178 named declarations have literal imported types in [Contracts.lean](formal/Contracts.lean). The 39 older types were retained. The 139 new signatures were frozen from the candidate types and read against the statements. These type tests detect subsequent drift. By themselves they do not establish that a theorem expresses the intended mathematics.

[The checker](src/lean_check.py) binds names and order to a separate inventory. It expects rejection of a change from 2,322 to 2,323 and six extra false-hypothesis mutations, one at a time. A missing, misnamed or duplicate axiom entry is also rejected. The kernel replay uses only the conventional axioms propext, Classical.choice and Quot.sound where needed. Seven declarations reported no axioms, including Certificate.monotone and Certificate.totals. See the [replay transcript](evidence/lean.log).

### How to read the strongest statements

* [OneEdge.oneGraph](formal/OneEdge.lean) quantifies over a reference walk and another walk with the same horizon, initial row and label set. A label is the triple of rank, destination and source. Each walk has ordinary cover steps and uses real day differences. Neither is assumed successful. The statement proves uniqueness of the selected ordered pair and equivalence between every compiled guard check on the second walk and slack plus that fixed relation.
* The assumptions in [Singleton.Walk](formal/Singleton.lean) include minimality of the starting row at the fixed terminal count, true covers, rank-respecting ordinary precedences and comparability of unit moves with guards. It does not require a maximal walk. With a truncated walk its selected relation is recomputed on the executed events. The original minimum row stays fixed. A correct prefix can still lack a continuation.
* [SharpFamily.everyK](formal/SharpFamily.lean) supplies two walks, their actual endpoints, the same-event condition, grading and opposite exact outcomes after both pass slack. At k ≥ 3 take dates 1, 3, 4, 4 and k−1 copies of 6, with level 1 required on [3,4]. The only nontrivial hit is on the original count process. All ranks above three stay at day 6. This family witnesses the need for an additional test. The numerical bound counts new arrows on the original events after the given slack tests. It makes no statement about arbitrary encodings or minimum description length.
* [Orders.Frame](formal/Orders.lean) takes an ordinary configuration predicate, a law and a predecessor relation. It requires ordinary transitions to preserve validity, the stated rank-block geometry, no higher-rank prerequisite, distinct co-ready ranks and the co-ready consequence of comparability. [Decision](formal/Decision.lean) uses direct unit/guard comparability and minimality for the existence equivalence. It requires no input exact continuation for the slack-to-success direction. [Normalize](formal/Normalize.lean) starts with actual successes as the endpoints of a path, and assumes strict progress only for the swap theorem.
* The proof translating the raw date problem to the ordinary ideal representation, the common construction for all non-top slices in Theorem 4 and the full interpolation interpretation of Theorem 7 remain arguments in the article. Neither calendar extraction, a Python implementation, compiler correctness nor the reported trial measurements are verified by the Lean declarations. The finite flat board is certified directly. Its identification with the entire retained-date family is also checked by enumeration.

### Important assumptions

* In Exchange, a gate has room for one step even if the empirical cap is reached. Encode the cap by an upper band and extend the ceiling above the allowed range, using at least x+1 for x at or above that cap. On real occupied dates with the hit rules this changes no feasible transition. The general rank representation including flat ceilings is proved on paper. The event-level arguments accept flat ceilings except where a stronger room condition is stated.
* Time zero in the path files can denote the initial empty count immediately before age a. In that indexing the area function adds the same initial n to every total. This translation preserves paths, gaps and interpolation. The numeric control integral uses the actual 420-day window without the extra coordinate.
* Bridge assumes a monotone clock visiting the compressed indices and nondecreasing available cumulative omission supply for every legal minimum-end path. Envelope uses an attained minimum terminal count, admissible suffix set and, for sharpness, supplied extremal paths. The chronological assignment argument for identified animals is in the text.
* [Priority.History](formal/Priority.lean) isolates the two nontrivial order invariants. The new [FirstSmaller](formal/FirstSmaller.lean) and [Decision](formal/Decision.lean) modules derive them from the slack-priority rule on supplied ordinary events. Full scalar coverage uses the separate equal-length condition.
* Certificate takes the four integer inequalities, a count-rank speed constraint, the listed 34 constant stretches, and the treatment totals as inputs. It does not validate the pixel coordinates, cohort labels, completeness of the death ledger or treatment assignment.

## Computational checks

| Test | Scope and result |
| --- | --- |
| [Ledger and graph](evidence/replica.log) | 202 records, 221 rational rectangles and 1,080 original comparison cases agreed with the earlier local analysis on the recorded comparison fields |
| [Joint and conditional analysis](tables/cases.csv) | 176 labelled specifications including conflicts and auxiliary male definitions, 134 feasible. All feasible conditional extrema agreed between path costs and bit sets |
| [Witness replay](src/check_witnesses.py) | 3,136 labelled endpoints, 49,388 individual reading tests, five deliberate mutations rejected. A witness proves feasibility. Optimality needs the bounds or enumeration |
| [R](src/independent.R) | Direct read of the raw SQLite in the original check, 576 and 4,372 distinct female minimum-end retained paths, all 25 conditional support sets reconstructed on calendar D. Uses the proved trimming relationship between different terminal counts |
| [OpenResearch cross-check](evidence/reader-comparison.log) | From the same A coordinates and separate parsing of public input, the eight arm endpoints, four mean bounds, 410 scalar top values and all 17 initial or changing component counts agree |
| [Small labelled masks](src/test_profiles.py) | 60,705 exhaustive registries with a single-window specification, including infeasible specifications, and 3,500 seeded tests. The enumeration has at most four records in the exhaustive part |
| [Connectivity](src/test_connect.py) | 31,950 specifications with H = 4 and 2,750 further cases. In 19,086 + 2,971 non-top slices the actual completed profiles were connected |
| [General rank moves](src/rank_check.py) | 207,384 four-day specifications with general nondecreasing integer ceilings and 3,000 seeded tests. These include 189,765 infeasible members of the exhaustive family. The universal history chain was checked on 12,332 positive-omission slices |
| [Flexible dates](src/test_calendar.py) | 2,200 labeled calendar tests. 953 empty and 1,247 feasible. Every one of 9,288 distinct conditional values matched explicit assignment and completion |
| [Common choices](tables/common.csv) | A realized history for each of 3,532 arm-specific totals. All 29,257 pairs below maximum survival checked against the raw count support and a shared profile before day 1,000 |
| [Full extension](src/extension.py) | Direct history comparison on 5,915 feasible small systems plus 4,500 seeded systems. The choice exists more often when retained counts need not be ordered |
| [Priority](src/priority.py) | Same 5,915 small feasible systems plus 10,000 seeded cases, including 9,136 nonlinear systems across the two sets. The acceptance path is checked against the full shifted-mask criterion |
| [Orders](src/orders.py) | Seven flat-ceiling families. A further 2,002 retained test families after filters, including 1,461 with no successful order. Across 1,598 successful orders the tests checked 2,036 insertions and 1,026 descending adjacent steps |
| [Constructive difference sets](tables/contrasts.csv) | 823 conditionally feasible female rows. All mean and survival projections agree with direct marginal summaries. An independent shift calculation in [check_pairs.py](src/check_pairs.py) agrees on both primary calendars for three timing rules |
| [Boundary examples](src/examples.py) | Tied withdrawals, uncertain dates, the four-record crossing obstruction and 1–6 independent four-day blocks checked by enumeration |

The [raw-input replay transcript](evidence/numerics.log) and [offline replay](evidence/portable312.log) include the numerical checks, with [formal results](evidence/lean.log) recorded separately. The formal and numerical transcripts report local runs on the checked sources. The [ordered histories](tables/section.csv) illustrate a single coherent choice, not estimates of the relative chances of the different histories.

### Independent order checks added in E

The order generators use different representations. The graph routine works with compressed columns and rank lists. Its comparator enumerates labelled subsets, then every admissible finish of a single free omission at the first positive slice. Two successive count rows are connected only when a monotone chain through every integer total exists in that literal set. The comparator recovers ordinary covers by pairwise dominance. Equality of the sets of labelled edges on complete paths gives equality of full languages here because a row fixes its executed ideal and all subsequent transitions depend only on that row.

| Grid in [test_singletons.py](src/test_singletons.py) | Inputs | Empty | Outside L | Compared | Strictly fewer full words than slack |
| --- | ---: | ---: | ---: | ---: | ---: |
| One window | 100,314 | 26,908 | 4,447 | 68,959 | 9 |
| Two to five windows and optional bands | 5,000 | 0 | 922 | 4,078 | 0 |
| Targeted examples with a necessary arrow | 288 | 0 | 0 | 288 | 288 |

* The first grid includes horizons 2–6, 2–6 records, nondecreasing multisets of dates from 1 through the horizon, 2 ≤ k < n with k ≤ 4, levels 1 to k−1, and endpoints 1 ≤ u < v ≤ H. All nine separations are on the same calendar 1, 3, 4, 4, 6, 6 at k = 3 and level 1.
* The second grid uses seed 4482399, horizons 4–11, 4–9 records, a feasible witness for window generation and up to three unary bands. Some windows cross the horizon. There are 3,043 such instances among the compared inputs. No inference about the prevalence of an obstruction follows from this sampling scheme.
* The last grid varies the guard rank from 1 to 4, the number of fixed trailing records from 0 to 2, the number of eligible guards from 1 to 4, and two gap parameters. The 288 inputs include 96 graded cases. Slack alone adds 720 invalid words. The uncompressed comparison adds 720 candidate arcs across these inputs. The minimum-rank construction adds 288. These two occurrences of 720 count different objects.
* The three grids compare 73,325 inputs. In the same traversal, 486,961 visits to ordinary prefixes include the empty and full walks. Among 439,865 visits that pass slack, the exact checks reject 1,455. The rule using only executed events and an additional variant using the original minimum rank agree with the literal test. Repeated visits to a row via different orders are intentional.
* Extra controls check horizon padding on the six- and seven-record templates through k = 24, using literal full-word enumeration through k = 7. Thirteen infeasible inputs at k = 4–16 have many candidate levels before filtering. For these odd-spaced dates the unchanged slack graph already has a cycle. The one-edge result concerns the required relation, including the case of an empty language.

[order_oracle.py](src/order_oracle.py) constructs all nonempty bounded families from unary bands and daily monotone ceilings for (d,k) equal to (2,1), (3,1–3), (4,1–3) and (5,1–2). Identical path families within a size are merged. Gaps independently range over 1–3. Of 113,337 gap instances on 2,679 families, 51,099 were graded and another 34,847 met L. The comparison covered 1,463,773 intervals on the latter two classes together. In intervals with multiple solutions, 976,331 word occurrences include 321,307 canonical ones. The remaining checks tested 916,030 individual insertion choices and 351,644 last-deviation swaps for families admitting some strictly progressive presentation. In 1,536 swaps the next move differed from the original priority move. These counts have different denominators.

[ordering_examples.py](src/ordering_examples.py) exercises the boundary examples including the one-hit failure of both priority guarantees outside L. [window_check.py](src/window_check.py) separately reads the female D registry rows and A rectangles with the two fixed k values from the support calculation. It checks 14 and 7 pre-horizon windows, 17 and 46 events, 14 and 46 guards, the fixed penultimate counts, failure of grading in both arms and failure of L in the control arm alone. No singleton arrow is used to obtain the empirical 46.44 days.


## Remaining limits

No causes were inferred from grip tests. The C57BL/6J analysis concerns two female groups and a male consistency check, all within a single study. The 52-record male sensitivity is not independent. No selection-adjusted confidence statement, causal treatment effect or human survival claim follows. Independent institutional confirmation of the original panel rosters and withdrawal rules would materially strengthen the application. The article should receive an outside mathematical review before any claim of priority.
