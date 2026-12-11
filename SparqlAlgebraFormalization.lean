-- Root of the `SparqlAlgebraFormalization` library.
import SparqlAlgebraFormalization.Basic
-- Definitions: syntax and semantics of the SPARQL set algebra ([SML10] §2, §4).
import SparqlAlgebraFormalization.Algebra
-- Supporting results: Props. 1–2, Lemma 2, congruence of `≡`.
import SparqlAlgebraFormalization.Properties
-- Equivalences: Figure 2 and Lemma 4 of [SML10], Figure 1 of [SML08].
import SparqlAlgebraFormalization.Figure2
import SparqlAlgebraFormalization.Lemma4
import SparqlAlgebraFormalization.Figure1
-- Worked rewrites.
import SparqlAlgebraFormalization.Examples
-- Verified query optimizer (reference implementation for `rust/core`).
import SparqlAlgebraFormalization.Optimizer.Semantics
import SparqlAlgebraFormalization.Optimizer.ProjLemmas
import SparqlAlgebraFormalization.Optimizer.Optimize
