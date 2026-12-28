# Reading the evidence tables

All input dates and totals are integer days. Each case is a conjunction of conditions. An empty set is a failed joint model. Zero is a permitted count or total only when it appears in a numeric field.

## Case identifier

For example, `F2.loss.A.base.0.free.oct.hit` denotes the rapamycin-group females, moving the disputed dates, the primary digitization, base tolerances, no calendar shift to the reading windows, no minimum rank, the October cutoff, and actual horizontal hits.

| Field | Meanings |
| --- | --- |
| panel | F1 and F2 are the original 50 females each, M1 and M2 the original 50 males each. M2+ adds two records to M2. The second digit is the arm |
| policy | dated = calendar D, loss = calendar L |
| reading | A = 62 primary traces across the four panels, AB adds the shorter traces, H4 is the separate sparse reading, a suffix _H4 intersects both sets of constraints |
| tol | base = 2 pixels horizontally and 3 vertically, wide = 5 each, own = tolerances stored with H4. In a combined reading only first-reader tolerances change |
| shift | Add this number of days to the translated observation windows. Separate sensitivity experiments in shifts.csv instead move trusted record dates |
| rule | free = union of feasible withdrawal counts from 0 through 12. first10 = all 12 withdrawals after at least 10 retained exits. delayed = all four lower-rank requirements. strict = all four requirements using preceding days. ranks = exact positions |
| deadline | oct = withdrawal completed by 6 October 2024. open = no earlier cutoff than the end of the model |
| test | hit = actual integer hits for horizontals. outer = bracket only, retaining an available integer fraction where required |

## Numerical results

* [cases.csv](tables/cases.csv) has 176 specifications, including the failed ones. W_min and W_max refer to all original members. m is a pipe-separated list of feasible plotted denominators. gridpoints counts possible (s,W) pairs. missing counts missing integer totals inside individual slice spans. top_gap uses 1 as the convention for no nonunit spacing, including a singleton. Failure notes are compact and need not isolate every inconsistent reading.
* [differences.csv](tables/differences.csv) pairs the two corresponding arms. Contrasts are exact fractions, treatment minus control. The rate columns are fractions of the original groups, multiplied by 100 to obtain percentage points. The two endpoints of one column need not agree with the extrema of another column in the same history.
* [contrasts.csv](tables/contrasts.csv) gives the female difference in total days for each exact difference of survivor counts, including the disjoint integer ranges. Percentage points equal twice the survivor difference because the groups have 50 records each. At 50 percentage points, the L and primary free mean maximum is 123.34 days.
* [joint.csv](tables/joint.csv) is the exact support at each count, after union over plotted denominators. Each interval is inclusive. For instance, `12993:13090` includes both endpoints. Adjacent runs have already been merged. [runs.csv](tables/runs.csv) separates denominators and stores one row per interval.
* [profiles.csv](tables/profiles.csv) contains registry count D, least retained prefix P, greatest Q and clipped maximum C where the fixed-calendar theorem is invoked. [components.csv](tables/components.csv) counts top trajectories at threshold zero and gives component counts at threshold one and the relevant spacing values. Each threshold uses distances in animal-days.
* [extension.csv](tables/extension.csv) gives the counts of rank events, chain lengths and scalar excess for the fixed cases with a single feasible recorded denominator. The field one_shared is a sufficient test using a fixed penultimate count and a missing immediate neighbor. A zero in this field does not reject the possibility of other obstructions. [priority.json](tables/priority.json) contains explicit unequal-length incomparable rank events in both primary dated arms. Each event lists rank, destination age and original age.
* [replica.csv](tables/replica.csv) reports the earlier-scope calendar and plot check. Y is the number still alive on the retained curve at day 1,000. It is not the no-withdrawal count s. [database.csv](tables/database.csv) and [rectangles.csv](tables/rectangles.csv) are its inputs after source extraction. [pixel_check.csv](tables/pixel_check.csv) records the color-run comparison.
* [four.csv](tables/four.csv), [subset.csv](tables/subset.csv), [budgets.csv](tables/budgets.csv), [design.csv](tables/design.csv), [shifts.csv](tables/shifts.csv) and [supplement.csv](tables/supplement.csv) give the rounded-constraint certificate, its 16 subsets, alternative budgets, design-only restrictions, one-day shifts and relaxed assay assumptions. The columns Lminus, weak, LminusFour and weakFour are differences of **totals**. Divide by 50 for days per mouse.
* [section.csv](tables/section.csv) is a four-record mathematical illustration. It contains no empirical measurements.

## Attainment and common choices

[by_hand.json](tables/by_hand.json) lists four explicit scenarios by age and supplies one hit age and cumulative retained count per A fragment. Repeated dates stand for distinct records. [witnesses.jsonl](tables/witnesses.jsonl) stores one line per extremizing history in the recorded model. Each specifies the dates used for uncertain tags, a permanent list of excluded tags, and the changed completion dates. Unlisted completions retain their registry exit. 1001 represents any date strictly after day 1,000 for an omission at or before 1,000. The associated date is synthetic, not asserted to be observed.

[common.csv](tables/common.csv) encodes a single choice at every possible total for each of the two primary female D groups. For a row and any s between smin and smax, use the mask in dropped. Use the earliest top witness in the same case to supply post-horizon flexible dates. Its flexible values are fixed across these rows. In early_omissions the tags are sorted by release age and then lexicographically. Assign first_finishes in order, then smax minus s further dates of 1,000 and s minus smin dates of 1,001. The pre-horizon exit multiset stays exactly exits_before_H. day_changed gives the only daily count reduced by one from the previous row. The first row of each arm has no predecessor.

This covers 19,484 control pairs and 9,773 rapamycin pairs below maximum survival. The uppermost count is deliberately excluded. The maximum area in each arm can also use its selected profile at that count. For other top values, consult the exact support and its distinct endpoint histories. The masks are examples that establish mathematical feasibility, without inferred probabilities or reported cause labels.
