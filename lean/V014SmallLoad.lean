import V014SmallBoundary
import V014SmallResidual
import V014SmallMask

namespace MinusOne.V014.Torus6
open MinusOne.V015

/-- The boundary lower and upper bounds apply to the same first-crossing prefix. -/
theorem counterexample_of_load (load : ResidualLoadBound) : CounterexampleAt6 := by
  refine ⟨endpoint true, endpoint false, endpoint_nonnegative true, endpoint_nonnegative false,
    endpoint_sameMargins, endpoint_positive true, endpoint_positive false, ?_⟩
  intro ms reach peak
  obtain ⟨t, ht, lo, hi⟩ := crossing_of_replay reach
  have lower := torus_boundary_lower _ lo hi
  have upper := boundary_at_prefix load ms t
  have small := peak t ht
  omega

/-- The concrete rectangular counterexample has no certificate premises. -/
theorem counterexample_at_6 : CounterexampleAt6 := counterexample_of_load residual_load

#print axioms counterexample_of_load
#print axioms counterexample_at_6

end MinusOne.V014.Torus6
