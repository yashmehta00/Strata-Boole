# Small-step (Structured) Operational Semantics for Boole

## Motivation and Decisions

To give Boole an independent meaning beyond its lowering to Strata Core, we need to give it a semantics. This semantics will ultimately need to be proven adequate wrt Strata semantics after lowering. Since only Strata's Operational Semantics are complete as of Nov '26, and a proof bridging two different types of semantics is unnecessarily hairy, we start with an Operational Semantics for Boole. 

Both to match Strata's convention and to benefit from modelling intermediate execution states (which better allow reasoning of non-termination, safety, and eventually concurrency properties), we choose a small-step, or structured, semantics for statement execution. We evaluate pure expressions atomically, like Core does, rather than breaking (e.g. arithmetic) down into additional bookkeeping steps.



