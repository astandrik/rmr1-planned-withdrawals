# Sources, versions and assumptions

Retrieved 28 December 2026. This software release contains derived numerical data and a small set of transcribed coordinates. The original database and source images remain at their respective sources. The package contains no credentials or chat transcripts.

## Source chain

The [RMR1 kickoff](https://levf.org/2023/02/26/rmr-updates-february-26-2023/) describes the first cohort and planned group sizes. The [design](https://levf.org/rmr-program/rmr1/rmr1-study-design/) describes survival-dependent sampling. The [October 2024 update](https://levf.org/2024/10/06/rmr-updates-october-6-2024/) explains retrospective exclusions and early operational adjustments. The [May 2025 update](https://levf.org/2025/05/31/rmr-updates-may-31-2025/) dates the last reported death. The [December 2026 update](https://levf.org/2026/12/01/2026-end-of-year-fundraiser/) notes sampling and collation difficulties. None authenticates the study database as a final, cause-coded ledger for the particular curves.

The [source repository](https://github.com/levfoundation/rmr1/tree/80de8e5edde9597857690c872bdabf52bd8c6652/data) is pinned at 80de8e5edde9597857690c872bdabf52bd8c6652. We use the database under data, not a similarly named root file. Each of the five fetched objects was matched byte for byte by SHA-256. The three repository files were also checked against their Git blob identities. The full retrieval URLs, byte counts and hashes are in [sources.json](inputs/sources.json).

| Object | Role |
| --- | --- |
| mouse_study.db | MouseData rows and GripStrength measurement dates. The 202 derived rows include all 200 primary records plus two male group-2 codes from a different cohort |
| group_description.csv | Treatment-group labels only. The study description refers to both mock and naive controls. Individual procedures cannot be inferred from this code alone |
| survival_data.json | Source snapshot cross-reference. Never counted as an independent cohort or merged into MouseData |
| short-F.jpg, short-M.jpg | Reduced comparison panels from the [organizers' discussion](https://levf.org/rmr-program/rmr1/rmr1-discussion-conclusions/). Their byte identities are part of the check |

The original [schedule graphic](https://i0.wp.com/levf.org/wp-content/uploads/2026/04/import-1775135321451-s3l2qk.webp?resize=1200%2C1316&ssl=1) and [legend](https://i0.wp.com/levf.org/wp-content/uploads/2026/04/import-1775135322762-3yz4pv.webp?resize=1000%2C349&ssl=1) were inspected separately. SHA-256 of the decoded HTTP bodies was 14dd27409047ea4c49b07654eab761f754194bfaee548bdfbf2c2704f25ed9a2 and c983a2c006b71ceed0f017be5a11fd660c3dd8d18ebde3fe72e98675ef0c4ce0. The survival landmarks are 40, 28, 16 and 8. The respective batch sizes are 4, 4, 2 and 2. The model uses group-level minima on the ranks. It cannot enforce the planned split by control procedure.

## Derived observations

[Segments](inputs/segments.csv) contains 101 traces from the first archived reading. The primary A subset comprises 62 of those. Width labels, endpoints and midpoints are preserved. [Anchors](inputs/anchors.csv) and [bands](inputs/bands.csv) record a second, sparser interpretation. These local transcriptions predate this secondary study. [Scales](inputs/scales.csv) and [ticks](inputs/ticks.csv) document the outer pairs and check points. The horizontal A and B centers are the lower middle integer columns of the inclusive endpoint pairs. The current code re-derives every rational rectangle and checks the colors against the pinned images. This is a check conditional on a previous choice of segments. It is not a new blinded selection of every visible pixel.

The published percentages are assumed to refer to the indicated groups, in units of age and fraction alive. Rectangles provide interval restrictions, not independent observational errors. Vertical readout rounding is not compounded with a second unreported rounding model. The four rounded ceilings were chosen after analyzing the limiting constraints. Treating them as rounded measurements instead of upper inequalities would require a new tolerance analysis.

## Ledger decisions

Each row of [database.csv](tables/database.csv) gives a public animal tag, sex, assigned arm code, cohort, recorded exit age if present, last eligible measurement age strictly before the dated exit, conflict flag, interval start if opened, and count of earlier qualifying visits. For a blank exit all eligible measurements may count. Age is a day difference from DOB. We did not infer event mechanism or treat a test date as cause of death.

All four flagged rows have a qualifying test strictly later than a filled date. Female 5077 and 5167 are the two treatment-side conflicts and become eligible at ages 580 and 842 in calendar L. Male controls include conflict 5009. Male group 2 includes conflict 5149. Additional male codes 5441 and 5452 are present only in the larger roster sensitivity. Giving them the same withdrawal cap is a sensitivity assumption.

In the absence of tag-to-curve confirmation we cannot establish linkage from feasibility. Failed feasibility rejects a joint interpretation of the roster, date rules, allowed labels and measured heights. It does not identify which input is wrong.

## Bibliographic checks

The [metadata snapshot](evidence/references.json) records all 35 bibliography entries checked as public work records or public landing pages. Eleven DOI metadata records were checked at Crossref and one at DataCite. The author profile link is a separate identifier. Metadata validation does not amount to checking the proof of a cited work, and the literature search is not exhaustive.
