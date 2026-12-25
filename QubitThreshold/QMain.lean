/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QMainThreshold
public import QubitThreshold.QMainEntropy
public import QubitThreshold.QPencilSampling

/-!
# The leading satisfiability threshold and entropy of random quantum k-SAT

* `RandomQSAT.sharp_threshold` and `RandomQSAT.sharp_threshold_varying`
  give the common leading constant for both thresholds.
* `RandomQSAT.sat_all_rows`, `RandomQSAT.sat_both` and
  `RandomQSAT.unsat_both` give the explicit window under both support laws.
* `RandomQSAT.entropy_both` controls the two entropy deficits on the same
  supports. `RandomQSAT.entropy_parametric` and `RandomQSAT.entropy_critical`
  give the profile and its endpoint at fixed local dimension and rank.
* `RandomQSAT.jointProb_independent_coefficients` and
  `RandomQSAT.jointProb_distinct_coefficients` identify these probabilities
  for sampled coefficients with absolutely continuous marginals.
-/
