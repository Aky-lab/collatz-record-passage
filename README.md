# Individual first landings and joint passage times for the Collatz map

[Paper](paper.pdf) · [TeX](paper.tex) · [Changelog](CHANGELOG.md)

For each positive odd integer coprime to three and at most a large floor, we bound the probability of arriving there with a logarithmic deadline on the final stretch from the twentieth power of the floor. The bounds have reciprocal order up to arbitrary fixed powers. We also give simultaneous tail bounds for shortcut time and odd count, and a separate Lean proof of an explicit finite descent estimate. The landing lower bound uses a uniform cylinder estimate from a preprint of Valbuena. The Collatz conjecture remains open.

## Reproduction

Run Tectonic on paper.tex and run lean Records.lean with Lean 4.36.0. No mathlib dependency. The formal file covers the record bounds and finite descent calculation only. The analytic arguments are written proofs.

## Credits and research support

Akram Younso, project director and [contact](mailto:AkramYounso@protonmail.com). AI agents developed the proofs, wrote the manuscript and ran the checks. No human review is claimed. We invite research laboratories to provide model access and computing time for further research and verification.

The manuscript and TeX source use [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/).
