import FHTActive

namespace MassSelection

-- MS01: algebraic certificate for the surviving cubic invariant.
-- d denotes m * D / 2. The hypothesis is M'' = d - K*M - 2*M^3.
theorem MS01_cubic_invariant (M V K d k : ℝ) :
    V * k^2 = -2*k*(-V*k/2) ∧
    -(d-K*M-2*M^3)*k/2 =
      2*k*(M*k^2-d/4)-2*M*(k^3-(M^2/2+K/4)*k) ∧
    -M*V*k = 2*M*(-V*k/2) := by
  constructor
  · ring
  constructor <;> ring

#print axioms MassSelection.MS01_cubic_invariant

end MassSelection
