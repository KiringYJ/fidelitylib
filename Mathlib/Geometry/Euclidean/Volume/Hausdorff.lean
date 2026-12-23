/-
Copyright (c) 2026 Weiyi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Weiyi Wang
-/
module

public import Mathlib.Geometry.Euclidean.Volume.Measure

import Mathlib.Util.OpenTheorem

/-! # Normalization of Hausdorff measure on Euclidean space -/

open MeasureTheory Measure Module

public section

/-- The factor converting Hausdorff measure to Lebesgue measure is the ratio of the volumes
of the Euclidean and supremum norm unit balls. In positive dimension, compare
[Simon, Chapter 1, (2.2) and Theorem 2.6](https://math.stanford.edu/~lms/ntu-gmt-text.pdf).
His covering cost is the volume of the Euclidean unit ball times half the diameter raised
to the power `d`, whereas `μH[d]` uses the full diameter to that power. The supremum norm
ball has volume `2 ^ d`. In dimension zero the two unit balls are singletons of measure one. -/
@[unproved]
theorem MeasureTheory.Measure.addHaarScalarFactor_hausdorffMeasure_eq (d : ℕ) :
    (↑(addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin d))) μH[d]) : ENNReal) =
      ENNReal.div (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1))
        (volume (Metric.ball (0 : Fin d → ℝ) 1))
        ⟨(Metric.measure_ball_pos (volume : Measure (Fin d → ℝ)) 0 zero_lt_one).ne',
          Or.inr measure_ball_ne_top⟩ := by sorry
