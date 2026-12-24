import Erdos1085

/-! Audit: final statements and axioms. Run with `lake env lean Audit.lean`. -/

open Erdos1085

-- Definitions on which the statements depend
#print Erdos1085.unitDistNum
#print Erdos1085.f
#print Erdos1085.nonOrthNum

-- Full Theorem 1 (formulas of the paper, including the sphere statement)
#check @Erdos1085.erdos_1085_main
#print axioms Erdos1085.erdos_1085_main
-- Theorem 1 for the `f` of Formal Conjectures: subtraction-free, in ℤ and in ℝ
#check @Erdos1085.erdos_1085_band
#print axioms Erdos1085.erdos_1085_band
#check @Erdos1085.erdos_1085_band_int
#print axioms Erdos1085.erdos_1085_band_int
#check @Erdos1085.erdos_1085_band_real
#print axioms Erdos1085.erdos_1085_band_real
-- The two halves separately, and the version as a maximum (without `⨆`)
#check @Erdos1085.erdos_1085_band_upper
#print axioms Erdos1085.erdos_1085_band_upper
#check @Erdos1085.erdos_1085_band_lower
#print axioms Erdos1085.erdos_1085_band_lower
#check @Erdos1085.erdos_1085_band_isGreatest
#print axioms Erdos1085.erdos_1085_band_isGreatest
-- Extremal sets lie on a sphere of radius 1/√2
#check @Erdos1085.erdos_1085_sphere
#print axioms Erdos1085.erdos_1085_sphere
-- Lemma 2 (`orth`): inequality and equality cases
#check @Erdos1085.orth_lemma
#print axioms Erdos1085.orth_lemma
#check @Erdos1085.orth_lemma_eq
#print axioms Erdos1085.orth_lemma_eq
-- Lemma 3 (`comp`), for one component and summed over closed sets
#check @Erdos1085.comp_bound
#print axioms Erdos1085.comp_bound
#check @Erdos1085.closed_bound
#print axioms Erdos1085.closed_bound
