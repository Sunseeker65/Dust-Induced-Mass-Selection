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

namespace FHTMS02

/-- The cubic invariant satisfies the actual differential Bloch equations. -/
theorem cubic_bloch {M V : ℝ → ℝ} (K d k t : ℝ)
    (hM : HasDerivAt M (V t) t)
    (hV : HasDerivAt V (d - K * M t - 2 * M t ^ 3) t) :
    HasDerivAt (fun u => M u * k^2 - d/4) (-2*k*(-V t*k/2)) t ∧
    HasDerivAt (fun u => -V u*k/2)
      (2*k*(M t*k^2-d/4)-2*M t*(k^3-(M t^2/2+K/4)*k)) t ∧
    HasDerivAt (fun u => k^3-(M u^2/2+K/4)*k) (2*M t*(-V t*k/2)) t := by
  refine ⟨?_, ?_, ?_⟩
  · exact ((hM.mul_const (k^2)).sub_const (d/4)).congr_deriv (by ring)
  · exact ((hV.neg.mul_const k).div_const 2).congr_deriv (by ring)
  · exact ((hasDerivAt_const t (k^3)).sub
      ((((hM.pow 2).div_const 2).add_const (K/4)).mul_const k)).congr_deriv (by ring)

/-- Periodicity of the explicit invariant, with periodic velocity explicit. -/
theorem cubic_periodic {M V : ℝ → ℝ} {T : ℝ} (K d k : ℝ)
    (hM : Function.Periodic M T) (hV : Function.Periodic V T) :
    Function.Periodic (fun t => M t*k^2-d/4) T ∧
    Function.Periodic (fun t => -V t*k/2) T ∧
    Function.Periodic (fun t => k^3-(M t^2/2+K/4)*k) T := by
  refine ⟨?_, ?_, ?_⟩
  · intro t
    dsimp
    rw [hM t]
  · intro t
    dsimp
    rw [hV t]
  · intro t
    dsimp
    rw [hM t]

/-- The dust term prevents the cubic invariant from vanishing at zero momentum. -/
theorem cubic_zero_momentum_nonzero (M d : ℝ) (hd : d ≠ 0) :
    M * (0 : ℝ)^2 - d/4 ≠ 0 := by
  intro h
  apply hd
  linarith

/-- Algebraic mass scaling of the acceleration at the selected mass. -/
theorem selected_acceleration (m lam a D K : ℝ) (hm : m^2 = lam) :
    m*(D/2-K*a-2*lam*a^3) = m*D/2-K*(m*a)-2*(m*a)^3 := by
  rw [← hm]
  ring

/-- Laurent coefficient at order four, in the real-residue q convention.
The coefficient equation is an explicit hypothesis, not a pole existence theorem. -/
theorem laurent_fourth_zero (c4 : ℂ) (h : 12*c4 = 6*c4) : c4 = 0 := by
  linear_combination h / 6

/-- The first odd regular coefficient of the scalar potential is nonzero
for every real mass ratio strictly above one, when dust is nonzero. -/
theorem odd_coefficient_nonzero (D n : ℝ) (hD : D ≠ 0) (hn : 1 < n) :
    D*n*(n-1)/4 ≠ 0 := by
  have hn0 : n ≠ 0 := by linarith
  have hn1 : n-1 ≠ 0 := by linarith
  exact div_ne_zero (mul_ne_zero (mul_ne_zero hD hn0) hn1) (by norm_num)

/-- Conditional algebraic selection once the local odd-coefficient condition
has been established by a separate analytic theorem. -/
theorem mass_ratio_selection (D n : ℝ) (hD : D ≠ 0) (hn : 0 < n)
    (h : D*n*(n-1)/4 = 0) : n = 1 := by
  have hn0 : n ≠ 0 := ne_of_gt hn
  have hz : D*n*(n-1) = 0 := by linarith
  have hsub := (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hD hn0)
  linarith

end FHTMS02

#print axioms FHTMS02.cubic_bloch
#print axioms FHTMS02.cubic_periodic
#print axioms FHTMS02.cubic_zero_momentum_nonzero
#print axioms FHTMS02.selected_acceleration
#print axioms FHTMS02.laurent_fourth_zero
#print axioms FHTMS02.odd_coefficient_nonzero
#print axioms FHTMS02.mass_ratio_selection
