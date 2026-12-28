# Authorship, use of AI and licensing

Anton Standrik (ORCID [0009-0004-3091-4951](https://orcid.org/0009-0004-3091-4951)) posed the research question, directed the study and personally checked the proofs, results, code and figures. He takes responsibility for the work.

## Contributions of AI tools

OpenAI GPT-6 in Codex searched the literature, reviewed sources and previously recorded plot coordinates, developed mathematical arguments, wrote and ran the analysis and verification code, formalized results in Lean, generated the figures, and drafted and revised the article and documentation.

Two GPT-6.3 Astra sessions in [OpenResearch](https://github.com/alphaXiv/OpenResearch) contributed. The first worked independently on the initial question and data, checked numerical results using a separate implementation and contributed the priority and reordering arguments. A second session started with an anonymized manuscript and raised the exact-count question. Codex and that reader independently reduced the candidates to one per relevant level. Codex then proposed a bound of one additional precedence in total and proved sharpness. The second reader received this stronger conjecture without the proof, supplied a separate proof, proposed padding at the horizon and checked the final formulations against the sources. Follow-up exchanges shared arguments. The last reading was static. The compiler and kernel checks were run separately.

These AI reviews are not external human peer review. The numerical calculations use public observations from one existing study. The examples with invented dates test mathematical statements and are identified as such.

## License boundaries

The [MIT license](LICENSE) applies to the original software, including the original Python, R and Lean sources. The figure helper [orx_figstyle.py](article/figs/orx_figstyle.py) retains its [upstream MIT notice](article/figs/ORX-LICENSE.txt), copyright 2026 alphaXiv.

The manuscript, its typesetting source and the article figures are provided separately from the software license. The preprint is subject to the [standard alphaXiv hosting license](https://www.alphaxiv.org/docs/submission-policy#license). No additional Creative Commons license is granted for the preprint.

The [LEV Foundation RMR1 project](https://levf.org/rmr-program/rmr1/rmr1-study-design/) supplied the public scientific sources for this secondary analysis. The repository includes our calculated age ledger, numerical readings, attainable sets, tables and model witnesses. Withdrawal assignments in a witness are hypothetical. Public animal tag numbers are used only to tie calculations to the source. The original [study database and metadata](https://github.com/levfoundation/rmr1/tree/80de8e5edde9597857690c872bdabf52bd8c6652/data) and [source images](https://levf.org/rmr-program/rmr1/rmr1-discussion-conclusions/) are not redistributed. No license to third-party material is claimed or implied. See [source versions, transformations and assumptions](SOURCES.md) and [input hashes](inputs/sources.json).
