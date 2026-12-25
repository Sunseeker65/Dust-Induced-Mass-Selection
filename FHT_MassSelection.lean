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

namespace FHTMS03

open Polynomial (X C)
open FHTN109LemniscateBridge (Pr orbEv orbD orbMul orbEv_deriv orbEv_mul)

/-- Dust-deformed orbit polynomial, using the existing FHT orbit algebra. -/
noncomputable def dustW (c D K lam : ℝ) : Polynomial ℝ :=
  C c + C D * X - C K * X^2 - C lam * X^4

noncomputable def dustA (D K lam : ℝ) : Polynomial ℝ :=
  C (D/2) - C K * X - C lam * X^3 - C lam * X^3

theorem dustW_eval (c D K lam x : ℝ) :
    (dustW c D K lam).eval x = c + D*x - K*x^2 - lam*x^4 := by
  simp [dustW, Polynomial.eval_mul, Polynomial.eval_pow]

theorem dustA_eval (D K lam x : ℝ) :
    (dustA D K lam).eval x = D/2 - K*x - 2*lam*x^3 := by
  (simp [dustA, Polynomial.eval_mul, Polynomial.eval_pow]; ring)

theorem dust_orbit_deriv {a v : ℝ → ℝ} {c D K lam : ℝ}
    (da : ∀ t, HasDerivAt a (v t) t)
    (dv : ∀ t, HasDerivAt v (D/2-K*a t-2*lam*a t^3) t)
    (fr : ∀ t, v t^2 = c+D*a t-K*a t^2-lam*a t^4)
    (g : Pr) (t : ℝ) :
    HasDerivAt (orbEv a v g) (orbEv a v (orbD (dustW c D K lam) (dustA D K lam) g) t) t := by
  apply orbEv_deriv da
  · intro s
    rw [dustA_eval]
    exact dv s
  · intro s
    rw [dustW_eval]
    exact fr s

theorem dust_orbit_mul {a v : ℝ → ℝ} {c D K lam : ℝ}
    (fr : ∀ t, v t^2 = c+D*a t-K*a t^2-lam*a t^4)
    (g h : Pr) (t : ℝ) :
    orbEv a v (orbMul (dustW c D K lam) g h) t = orbEv a v g t * orbEv a v h t := by
  apply orbEv_mul
  intro s
  rw [dustW_eval]
  exact fr s

/-- Frobenius denominator before the resonant index. -/
def den (n j : ℕ) : ℝ := (j : ℝ) * (2*(n : ℝ)+1-j)

theorem den_pos (n j : ℕ) (hj : 0 < j) (hjn : j ≤ 2*n) : 0 < den n j := by
  unfold den
  have h1 : (0 : ℝ) < j := by exact_mod_cast hj
  have h2 : (j : ℝ) ≤ 2*(n : ℝ) := by exact_mod_cast hjn
  exact mul_pos h1 (by linarith)

theorem den_resonance (n : ℕ) : den n (2*n+1) = 0 := by
  simp [den, Nat.cast_add, Nat.cast_mul]

/-- Leading even coefficients, with one factor of energy per step. -/
noncomputable def evenLead (n : ℕ) : ℕ → ℝ
  | 0 => 1
  | j+1 => evenLead n j / den n (2*(j+1))

theorem evenLead_pos (n j : ℕ) (hj : j ≤ n) : 0 < evenLead n j := by
  induction j with
  | zero => norm_num [evenLead]
  | succ j ih =>
    rw [evenLead]
    exact div_pos (ih (by omega)) (den_pos n _ (by omega) (by omega))

/-- Leading odd coefficients after factoring out the first odd potential coefficient.
Index j corresponds to Frobenius order 2*j+1. -/
noncomputable def oddLead (n : ℕ) : ℕ → ℝ
  | 0 => 0
  | j+1 => (oddLead n j + evenLead n j) / den n (2*(j+1)+1)

theorem oddLead_nonneg (n j : ℕ) (hj : j < n) : 0 ≤ oddLead n j := by
  induction j with
  | zero => simp [oddLead]
  | succ j ih =>
    rw [oddLead]
    exact div_nonneg (add_nonneg (ih (by omega)) (le_of_lt (evenLead_pos n j (by omega))))
      (le_of_lt (den_pos n _ (by omega) (by omega)))

/-- At resonance the last step has no denominator. -/
noncomputable def resonanceLead (n : ℕ) : ℝ := oddLead n (n-1) + evenLead n (n-1)

theorem resonanceLead_pos (n : ℕ) (hn : 0 < n) : 0 < resonanceLead n := by
  unfold resonanceLead
  exact add_pos_of_nonneg_of_pos (oddLead_nonneg n _ (by omega)) (evenLead_pos n _ (by omega))

theorem resonance_obstruction (n : ℕ) (hn : 2 ≤ n) (D : ℝ) (hD : D ≠ 0) :
    (-D*(n : ℝ)*((n : ℝ)-1)/4) * resonanceLead n ≠ 0 := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  exact mul_ne_zero (div_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hD) hn0)
    (by linarith)) (by norm_num)) (ne_of_gt (resonanceLead_pos n (by omega)))

theorem resonance_coefficient_2 :
    ((2 : ℝ)*(2-1)/4)*resonanceLead 2 = (1 : ℝ)/6 := by
  norm_num [resonanceLead, oddLead, evenLead, den]

theorem resonance_coefficient_3 :
    ((3 : ℝ)*(3-1)/4)*resonanceLead 3 = (1 : ℝ)/25 := by
  norm_num [resonanceLead, oddLead, evenLead, den]

theorem resonance_coefficient_4 :
    ((4 : ℝ)*(4-1)/4)*resonanceLead 4 = (2 : ℝ)/735 := by
  norm_num [resonanceLead, oddLead, evenLead, den]

theorem resonance_coefficient_5 :
    ((5 : ℝ)*(5-1)/4)*resonanceLead 5 = (1 : ℝ)/11907 := by
  norm_num [resonanceLead, oddLead, evenLead, den]

theorem resonance_coefficient_6 :
    ((6 : ℝ)*(6-1)/4)*resonanceLead 6 = (1 : ℝ)/686070 := by
  norm_num [resonanceLead, oddLead, evenLead, den]

theorem resonance_coefficient_7 :
    ((7 : ℝ)*(7-1)/4)*resonanceLead 7 = (2 : ℝ)/124227675 := by
  norm_num [resonanceLead, oddLead, evenLead, den]

theorem resonance_coefficient_8 :
    ((8 : ℝ)*(8-1)/4)*resonanceLead 8 = (8 : ℝ)/65219529375 := by
  norm_num [resonanceLead, oddLead, evenLead, den]

theorem resonance_coefficient_9 :
    ((9 : ℝ)*(9-1)/4)*resonanceLead 9 = (2 : ℝ)/2931980176125 := by
  norm_num [resonanceLead, oddLead, evenLead, den]

theorem resonance_coefficient_10 :
    ((10 : ℝ)*(10-1)/4)*resonanceLead 10 = (1 : ℝ)/346400130626550 := by
  norm_num [resonanceLead, oddLead, evenLead, den]

theorem resonance_coefficient_11 :
    ((11 : ℝ)*(11-1)/4)*resonanceLead 11 = (1 : ℝ)/104156221095210375 := by
  norm_num [resonanceLead, oddLead, evenLead, den]

theorem resonance_coefficient_12 :
    ((12 : ℝ)*(12-1)/4)*resonanceLead 12 = (2 : ℝ)/77703211609362714375 := by
  norm_num [resonanceLead, oddLead, evenLead, den]

end FHTMS03

#print axioms FHTMS03.dustW_eval
#print axioms FHTMS03.dustA_eval
#print axioms FHTMS03.dust_orbit_deriv
#print axioms FHTMS03.dust_orbit_mul
#print axioms FHTMS03.den_pos
#print axioms FHTMS03.den_resonance
#print axioms FHTMS03.evenLead_pos
#print axioms FHTMS03.oddLead_nonneg
#print axioms FHTMS03.resonanceLead_pos
#print axioms FHTMS03.resonance_obstruction
#print axioms FHTMS03.resonance_coefficient_2
#print axioms FHTMS03.resonance_coefficient_3
#print axioms FHTMS03.resonance_coefficient_4
#print axioms FHTMS03.resonance_coefficient_5
#print axioms FHTMS03.resonance_coefficient_6
#print axioms FHTMS03.resonance_coefficient_7
#print axioms FHTMS03.resonance_coefficient_8
#print axioms FHTMS03.resonance_coefficient_9
#print axioms FHTMS03.resonance_coefficient_10
#print axioms FHTMS03.resonance_coefficient_11
#print axioms FHTMS03.resonance_coefficient_12

namespace FHTMS04

open FHTMS03

/-- The leading even coefficient is uniquely forced by the triangular recursion. -/
theorem even_recursion_unique (n : ℕ) (e : ℕ → ℝ)
    (h0 : e 0 = 1)
    (hs : ∀ j, j < n → den n (2*(j+1)) * e (j+1) = e j) :
    ∀ j, j ≤ n → e j = evenLead n j := by
  intro j
  induction j with
  | zero => intro _; simpa [evenLead] using h0
  | succ j ih =>
    intro hj
    rw [evenLead]
    have hd := den_pos n (2*(j+1)) (by omega) (by omega)
    apply (eq_div_iff (ne_of_gt hd)).2
    rw [mul_comm, hs j (by omega), ih (by omega)]

/-- The odd leading coefficient is forced by the first odd potential term.
The hypotheses describe the leading coefficient recursion, not its analytic derivation. -/
theorem odd_recursion_unique (n : ℕ) (v : ℝ) (e o : ℕ → ℝ)
    (he : ∀ j, j ≤ n → e j = evenLead n j)
    (h0 : o 0 = 0)
    (hs : ∀ j, j+1 < n → den n (2*(j+1)+1) * o (j+1) = o j + v * e j) :
    ∀ j, j < n → o j = v * oddLead n j := by
  intro j
  induction j with
  | zero => intro _; simp [oddLead, h0]
  | succ j ih =>
    intro hj
    rw [oddLead]
    have hd := den_pos n (2*(j+1)+1) (by omega) (by omega)
    rw [← mul_div_assoc]
    apply (eq_div_iff (ne_of_gt hd)).2
    rw [mul_comm (o (j+1)), hs j (by omega), ih (by omega), he j (by omega)]
    ring

/-- A zero resonant leading coefficient forces the first odd potential coefficient to vanish. -/
theorem resonance_forces_odd_zero (n : ℕ) (hn : 0 < n) (v : ℝ)
    (e o : ℕ → ℝ) (he : ∀ j, j ≤ n → e j = evenLead n j)
    (ho : ∀ j, j < n → o j = v * oddLead n j)
    (hr : o (n-1) + v * e (n-1) = 0) : v = 0 := by
  rw [ho _ (by omega), he _ (by omega), ← mul_add] at hr
  exact (mul_eq_zero.mp hr).resolve_right (ne_of_gt (resonanceLead_pos n hn))

/-- The local indicial condition, when supplied by a meromorphic spectral theorem,
forces the positive mass ratio to equal the nonnegative integer pole index. -/
theorem indicial_integer (r : ℝ) (l : ℕ) (hr : 0 < r)
    (h : r*(r+1) = (l : ℝ)*((l : ℝ)+1)) : r = l := by
  have hl : 0 ≤ (l : ℝ) := by positivity
  have hp : (r-(l : ℝ))*(r+(l : ℝ)+1) = 0 := by nlinarith [h]
  have hn : r+(l : ℝ)+1 ≠ 0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_right hn)

/-- Local selection from the indicial and odd Laurent conditions.
Both spectral conditions remain explicit hypotheses. -/
theorem local_selection (r D : ℝ) (l : ℕ) (hr : 0 < r) (hD : D ≠ 0)
    (hi : r*(r+1) = (l : ℝ)*((l : ℝ)+1))
    (ho : D*r*(r-1)/4 = 0) : r = 1 ∧ l = 1 := by
  have h := FHTMS02.mass_ratio_selection D r hD hr ho
  have hl := indicial_integer r l hr hi
  refine ⟨h, ?_⟩
  have hc : (l : ℝ) = 1 := hl.symm.trans h
  exact_mod_cast hc

/-- The selected positive ratio is equivalent to the squared mass relation. -/
theorem positive_mass_from_ratio (m s : ℝ) (hs : 0 < s) (h : m/s = 1) : m = s := by
  have hh := (div_eq_iff (ne_of_gt hs)).mp h
  simpa using hh

/-- The cubic Bloch vector has constant squared norm along its differential flow. -/
theorem bloch_norm_deriv {P Q R : ℝ → ℝ} (M k t : ℝ)
    (hp : HasDerivAt P (-2*k*Q t) t)
    (hq : HasDerivAt Q (2*k*P t-2*M*R t) t)
    (hr : HasDerivAt R (2*M*Q t) t) :
    HasDerivAt (fun u => P u^2+Q u^2+R u^2) 0 t := by
  exact (((hp.pow 2).add (hq.pow 2)).add (hr.pow 2)).congr_deriv (by ring)

end FHTMS04

#print axioms FHTMS04.even_recursion_unique
#print axioms FHTMS04.odd_recursion_unique
#print axioms FHTMS04.resonance_forces_odd_zero
#print axioms FHTMS04.indicial_integer
#print axioms FHTMS04.local_selection
#print axioms FHTMS04.positive_mass_from_ratio
#print axioms FHTMS04.bloch_norm_deriv

namespace FHTMS05
open FHTMS03 FHTMS04

/-- Eliminate the leading coefficient sequences from the resonant recursion. -/
theorem recursion_compatibility (n : ℕ) (hn : 0 < n) (v : ℝ)
    (e o : ℕ → ℝ) (he0 : e 0 = 1) (ho0 : o 0 = 0)
    (he : ∀ j, j < n → den n (2*(j+1)) * e (j+1) = e j)
    (ho : ∀ j, j+1 < n → den n (2*(j+1)+1) * o (j+1) = o j + v * e j)
    (hr : o (n-1) + v * e (n-1) = 0) : v = 0 := by
  have heq := even_recursion_unique n e he0 he
  have hoq := odd_recursion_unique n v e o heq ho0 ho
  exact resonance_forces_odd_zero n hn v e o heq hoq hr

/-- No compatible leading recursion at a higher integer dust mass. -/
theorem dust_recursion_impossible (n : ℕ) (hn : 2 ≤ n) (D : ℝ) (hD : D ≠ 0)
    (e o : ℕ → ℝ) (he0 : e 0 = 1) (ho0 : o 0 = 0)
    (he : ∀ j, j < n → den n (2*(j+1)) * e (j+1) = e j)
    (ho : ∀ j, j+1 < n → den n (2*(j+1)+1) * o (j+1) =
      o j + (-D*(n : ℝ)*((n : ℝ)-1)/4) * e j)
    (hr : o (n-1) + (-D*(n : ℝ)*((n : ℝ)-1)/4) * e (n-1) = 0) : False := by
  have hz := recursion_compatibility n (by omega) (-D*(n : ℝ)*((n : ℝ)-1)/4)
    e o he0 ho0 he ho hr
  exact resonance_obstruction n hn D hD (by rw [hz, zero_mul])

/-- Integer selection from compatibility, without assuming the odd coefficient vanishes. -/
theorem integer_selection (n : ℕ) (hn : 0 < n) (D : ℝ) (hD : D ≠ 0)
    (e o : ℕ → ℝ) (he0 : e 0 = 1) (ho0 : o 0 = 0)
    (he : ∀ j, j < n → den n (2*(j+1)) * e (j+1) = e j)
    (ho : ∀ j, j+1 < n → den n (2*(j+1)+1) * o (j+1) =
      o j + (-D*(n : ℝ)*((n : ℝ)-1)/4) * e j)
    (hr : o (n-1) + (-D*(n : ℝ)*((n : ℝ)-1)/4) * e (n-1) = 0) : n = 1 := by
  by_contra h
  exact dust_recursion_impossible n (by omega) D hD e o he0 ho0 he ho hr

/-- The selected ratio yields a positive square-root mass. -/
theorem selected_mass_sqrt (m lam : ℝ) (hl : 0 < lam)
    (h : m / Real.sqrt lam = 1) : m = Real.sqrt lam := by
  exact positive_mass_from_ratio m (Real.sqrt lam) (Real.sqrt_pos.2 hl) h

/-- Local indicial and recursion assumptions imply the physical mass relation. -/
theorem mass_from_recursion (m lam D : ℝ) (hl : 0 < lam) (hm : 0 < m)
    (hD : D ≠ 0) (n : ℕ)
    (hi : (m / Real.sqrt lam)*(m / Real.sqrt lam+1) = (n : ℝ)*((n : ℝ)+1))
    (e o : ℕ → ℝ) (he0 : e 0 = 1) (ho0 : o 0 = 0)
    (he : ∀ j, j < n → den n (2*(j+1)) * e (j+1) = e j)
    (ho : ∀ j, j+1 < n → den n (2*(j+1)+1) * o (j+1) =
      o j + (-D*(n : ℝ)*((n : ℝ)-1)/4) * e j)
    (hr : o (n-1) + (-D*(n : ℝ)*((n : ℝ)-1)/4) * e (n-1) = 0) :
    m = Real.sqrt lam := by
  have hp : 0 < m / Real.sqrt lam := div_pos hm (Real.sqrt_pos.2 hl)
  have hratio := indicial_integer (m / Real.sqrt lam) n hp hi
  have hnreal : (0 : ℝ) < (n : ℝ) := by rw [← hratio]; exact hp
  have hn : 0 < n := by exact_mod_cast hnreal
  have h1 := integer_selection n hn D hD e o he0 ho0 he ho hr
  apply selected_mass_sqrt m lam hl
  simpa [h1] using hratio

end FHTMS05

#print axioms FHTMS05.recursion_compatibility
#print axioms FHTMS05.dust_recursion_impossible
#print axioms FHTMS05.integer_selection
#print axioms FHTMS05.selected_mass_sqrt
#print axioms FHTMS05.mass_from_recursion

namespace FHTMS06

/-- Scalar reduction of the rotated Dirac system, with complex coefficients. -/
theorem scalar_reduction (M V k u w : ℂ) :
    -Complex.I*V*u-Complex.I*M*(-Complex.I*M*u+k*w)
      + k*(-k*u+Complex.I*M*w) = -(k^2+M^2+Complex.I*V)*u := by
  linear_combination M^2*u*Complex.I_sq

/-- Opposite scalar component of the same first order system. -/
theorem scalar_reduction_other (M V k u w : ℂ) :
    Complex.I*V*w+Complex.I*M*(-k*u+Complex.I*M*w)
      - k*(-Complex.I*M*u+k*w) = -(k^2+M^2-Complex.I*V)*w := by
  linear_combination M^2*w*Complex.I_sq

/-- The third order scalar invariant has a conserved quadratic expression.
Here q is the coefficient in y'' = q*y. -/
theorem scalar_spectral_integral {q b c d : ℝ → ℝ} (t : ℝ)
    (hq : HasDerivAt q (deriv q t) t)
    (hb : HasDerivAt b (c t) t)
    (hc : HasDerivAt c (d t) t)
    (hd : HasDerivAt d (4*q t*c t+2*deriv q t*b t) t) :
    HasDerivAt (fun s => c s^2-2*b s*d s+4*q s*b s^2) 0 t := by
  apply (((hc.pow 2).sub ((hb.const_mul 2).mul hd)).add
    ((hq.const_mul 4).mul (hb.pow 2))).congr_deriv
  norm_num; ring

/-- Leading pole balance of the scalar third order invariant.
For b ~ z^(-p), q ~ A*z^(-2), the indicial coefficient factors. -/
theorem scalar_pole_factor (p A : ℂ) :
    -p*(p+1)*(p+2)+4*A*p+4*A = (p+1)*(4*A-p*(p+2)) := by ring

/-- A positive even pole order forces the triangular scalar pole strength. -/
theorem scalar_even_pole_strength (n : ℕ) (A : ℂ)
    (h : -(2*(n : ℂ))*(2*(n : ℂ)+1)*(2*(n : ℂ)+2)
      +4*A*(2*(n : ℂ))+4*A = 0) : A = (n : ℂ)*((n : ℂ)+1) := by
  have hp : (2*(n : ℂ)+1)*(4*A-(2*(n : ℂ))*(2*(n : ℂ)+2)) = 0 := by
    rw [← scalar_pole_factor]
    exact h
  have hn : 2*(n : ℂ)+1 ≠ 0 := by
    intro hz
    have hr := congrArg Complex.re hz
    simp at hr
    have hn0 : 0 ≤ (n : ℝ) := by positivity
    linarith
  have hz := (mul_eq_zero.mp hp).resolve_left hn
  linear_combination hz / 4

/-- The first odd Laurent coefficient follows directly from the Miura map.
The real-residue convention uses a formal variable with residue one. -/
theorem miura_first_odd (r D : ℂ) :
    2*r^2*(-D/8)-r*2*(-D/8) = -D*r*(r-1)/4 := by ring

end FHTMS06

#print axioms FHTMS06.scalar_reduction
#print axioms FHTMS06.scalar_reduction_other
#print axioms FHTMS06.scalar_spectral_integral
#print axioms FHTMS06.scalar_pole_factor
#print axioms FHTMS06.scalar_even_pole_strength
#print axioms FHTMS06.miura_first_odd

namespace FHTMS07

-- Leading Laurent coefficients of the stationary scalar hierarchy.
-- The coefficient extraction from analytic functions is a separate obligation.
theorem hierarchy_balance (j A c d : ℂ)
    (h : -8*(j+1)*d =
      (2*j)*(2*j+1)*(2*j+2)*c-8*A*j*c-4*A*c) :
    2*(j+1)*d = (2*j+1)*(A-j*(j+1))*c := by
  linear_combination -h / 4

theorem hierarchy_factor_nonzero (j : ℕ) : (2*(j : ℂ)+1) ≠ 0 := by
  intro h
  have hr := congrArg Complex.re h
  simp at hr
  have hn : 0 ≤ (j : ℝ) := by positivity
  linarith

theorem hierarchy_den_nonzero (j : ℕ) : (2*((j : ℂ)+1)) ≠ 0 := by
  intro h
  have hr := congrArg Complex.re h
  simp at hr
  have hn : 0 ≤ (j : ℝ) := by positivity
  linarith

theorem hierarchy_step_nonzero (A : ℂ) (c : ℕ → ℂ) (j : ℕ)
    (hc : c j ≠ 0) (hA : A ≠ (j : ℂ)*((j : ℂ)+1))
    (h : 2*((j : ℂ)+1)*c (j+1) =
      (2*(j : ℂ)+1)*(A-(j : ℂ)*((j : ℂ)+1))*c j) : c (j+1) ≠ 0 := by
  intro hz
  rw [hz, mul_zero] at h
  exact (mul_ne_zero (mul_ne_zero (hierarchy_factor_nonzero j) (sub_ne_zero.mpr hA)) hc) h.symm

theorem hierarchy_nonvanishing (A : ℂ) (c : ℕ → ℂ) (N : ℕ)
    (h0 : c 0 ≠ 0)
    (hA : ∀ j < N, A ≠ (j : ℂ)*((j : ℂ)+1))
    (h : ∀ j < N, 2*((j : ℂ)+1)*c (j+1) =
      (2*(j : ℂ)+1)*(A-(j : ℂ)*((j : ℂ)+1))*c j) : c N ≠ 0 := by
  induction N with
  | zero => exact h0
  | succ N ih =>
    exact hierarchy_step_nonzero A c N
      (ih (fun j hj => hA j (by omega)) (fun j hj => h j (by omega)))
      (hA N (by omega)) (h N (by omega))

-- Termination of the leading coefficient hierarchy forces an integer index.
theorem hierarchy_termination (A : ℂ) (c : ℕ → ℂ) (N : ℕ)
    (h0 : c 0 ≠ 0) (hz : c (N+1) = 0)
    (h : ∀ j ≤ N, 2*((j : ℂ)+1)*c (j+1) =
      (2*(j : ℂ)+1)*(A-(j : ℂ)*((j : ℂ)+1))*c j) :
    ∃ j : ℕ, j ≤ N ∧ A = (j : ℂ)*((j : ℂ)+1) := by
  by_contra hn
  apply hierarchy_nonvanishing A c (N+1) h0
    (fun j hj he => hn ⟨j, by omega, he⟩) (fun j hj => h j (by omega))
  exact hz

theorem hierarchy_positive_mass (r : ℝ) (hr : 0 < r) (c : ℕ → ℂ) (N : ℕ)
    (h0 : c 0 ≠ 0) (hz : c (N+1) = 0)
    (h : ∀ j ≤ N, 2*((j : ℂ)+1)*c (j+1) =
      (2*(j : ℂ)+1)*((r : ℂ)*((r : ℂ)+1)-(j : ℂ)*((j : ℂ)+1))*c j) :
    ∃ j : ℕ, j ≤ N ∧ 0 < j ∧ r = (j : ℝ) := by
  obtain ⟨j, hj, he⟩ := hierarchy_termination ((r : ℂ)*((r : ℂ)+1)) c N h0 hz h
  have hre := congrArg Complex.re he
  simp [Complex.mul_re] at hre
  have hratio := FHTMS04.indicial_integer r j hr hre
  refine ⟨j, hj, ?_, hratio⟩
  by_contra hn
  have hj0 : j = 0 := by omega
  simp [hj0] at hratio
  linarith

-- Symmetric square of the scalar equation and its conserved Wronskian.
theorem symmetric_square_second (q u v du dv : ℂ) :
    q*u*v+2*du*dv+u*(q*v) = 2*q*(u*v)+2*du*dv := by ring

theorem symmetric_square_third (q dq u v du dv : ℂ) :
    2*dq*u*v+2*q*du*v+2*q*u*dv+2*(q*u)*dv+2*du*(q*v) =
    4*q*(du*v+u*dv)+2*dq*(u*v) := by ring

theorem symmetric_square_integral (q u v du dv : ℂ) :
    (du*v+u*dv)^2-2*(u*v)*(2*q*(u*v)+2*du*dv)+4*q*(u*v)^2 =
    (du*v-u*dv)^2 := by ring

theorem wronskian_derivative (q u v du dv : ℂ) :
    (q*u)*v+du*dv-du*dv-u*(q*v) = 0 := by ring

theorem complex_spectral_integral (q dq b c d : ℂ) :
    2*c*d-2*c*d-2*b*(4*q*c+2*dq*b)+4*dq*b^2+8*q*b*c = 0 := by ring

-- The leading coefficient of a polynomial invariant cannot disappear
-- before a triangular pole strength is reached.
theorem hierarchy_first_zero (A : ℂ) (c : ℕ → ℂ) (j : ℕ)
    (hc : c j ≠ 0) (hz : c (j+1) = 0)
    (h : 2*((j : ℂ)+1)*c (j+1) =
      (2*(j : ℂ)+1)*(A-(j : ℂ)*((j : ℂ)+1))*c j) :
    A = (j : ℂ)*((j : ℂ)+1) := by
  by_contra hn
  exact hierarchy_step_nonzero A c j hc hn h hz

-- Elimination of the matrix entries without division by the spectral parameter.
theorem dirac_commutator_scalar (M V W k a b c B C E : ℂ)
    (h1 : B = -2*Complex.I*M*b-2*k*a)
    (h2 : C = -2*Complex.I*V*b-2*Complex.I*M*B-2*k^2*(c+b))
    (h3 : E = -2*Complex.I*W*b-4*Complex.I*V*B-2*Complex.I*M*C-
      2*k^2*(2*Complex.I*M*(c-b)-4*k*a)) :
    E = 4*(-k^2-M^2-Complex.I*V)*B+2*(-2*M*V-Complex.I*W)*b := by
  linear_combination h3 - 2*Complex.I*M*h2 + 4*k^2*h1 +
    (4*M*V*b+4*M^2*B)*Complex.I_sq

end FHTMS07

#print axioms FHTMS07.hierarchy_balance
#print axioms FHTMS07.hierarchy_factor_nonzero
#print axioms FHTMS07.hierarchy_den_nonzero
#print axioms FHTMS07.hierarchy_step_nonzero
#print axioms FHTMS07.hierarchy_nonvanishing
#print axioms FHTMS07.hierarchy_termination
#print axioms FHTMS07.hierarchy_positive_mass
#print axioms FHTMS07.symmetric_square_second
#print axioms FHTMS07.symmetric_square_third
#print axioms FHTMS07.symmetric_square_integral
#print axioms FHTMS07.wronskian_derivative
#print axioms FHTMS07.complex_spectral_integral
#print axioms FHTMS07.hierarchy_first_zero
#print axioms FHTMS07.dirac_commutator_scalar

namespace FHTMS08

-- Joint leading and first odd Laurent hierarchy, in real normalized coordinates.
theorem odd_initial (c d v : ℝ)
    (h : -4*d = -2*v*c) : d = v*c/2 := by linarith

theorem even_step_positive (n j : ℕ) (c d : ℝ) (hj : j < n) (hc : 0 < c)
    (h : 2*((j : ℝ)+1)*d = (2*(j : ℝ)+1)*((n : ℝ)*((n : ℝ)+1)-(j : ℝ)*((j : ℝ)+1))*c) : 0 < d := by
  have hjr : (j : ℝ) < n := by exact_mod_cast hj
  have hj0 : 0 ≤ (j : ℝ) := by positivity
  have hn0 : 0 ≤ (n : ℝ) := by positivity
  have hf : 0 < (n : ℝ)*((n : ℝ)+1)-(j : ℝ)*((j : ℝ)+1) := by
    nlinarith [mul_pos (sub_pos.mpr hjr) (show 0 < (n : ℝ)+(j : ℝ)+1 by linarith)]
  have hp : 0 < (2*(j : ℝ)+1)*((n : ℝ)*((n : ℝ)+1)-(j : ℝ)*((j : ℝ)+1))*c := by positivity
  rw [← h] at hp
  by_contra hn
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_gt hn))) hp

theorem even_positive_range (n : ℕ) (c : ℕ → ℝ) (h0 : 0 < c 0)
    (h : ∀ j < n, 2*((j : ℝ)+1)*c (j+1) = (2*(j : ℝ)+1)*((n : ℝ)*((n : ℝ)+1)-(j : ℝ)*((j : ℝ)+1))*c j) :
    ∀ j ≤ n, 0 < c j := by
  intro j
  induction j with
  | zero => intro _; exact h0
  | succ j ih =>
    intro hj
    exact even_step_positive n j _ _ (by omega) (ih (by omega)) (h j (by omega))

theorem odd_factor_positive (n j : ℕ) (hj : 1 ≤ j) (hn : j ≤ n+1) :
    0 < 4*(n : ℝ)*((n : ℝ)+1)-(2*(j : ℝ)-3)*(2*(j : ℝ)-1) := by
  have h1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have h2 : (j : ℝ) ≤ (n : ℝ)+1 := by exact_mod_cast hn
  have h3 : 0 ≤ (n : ℝ) := by positivity
  have hp : 0 < (2*(n : ℝ)-2*(j : ℝ)+3)*(2*(n : ℝ)+2*(j : ℝ)-1) := by
    apply mul_pos
    · linarith
    · linarith
  nlinarith

theorem odd_step_positive (n j : ℕ) (c d e : ℝ) (hj : 1 ≤ j) (hn : j ≤ n)
    (hc : 0 < c) (hd : 0 ≤ d)
    (h : 4*(2*(j : ℝ)-1)*e = (2*(j : ℝ)-2)*(4*(n : ℝ)*((n : ℝ)+1)-(2*(j : ℝ)-3)*(2*(j : ℝ)-1))*d+(8*(j : ℝ)-2)*c) : 0 < e := by
  have hjr : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hf := odd_factor_positive n j hj (by omega)
  have hnon : 0 ≤ (2*(j : ℝ)-2)*(4*(n : ℝ)*((n : ℝ)+1)-(2*(j : ℝ)-3)*(2*(j : ℝ)-1))*d :=
    mul_nonneg (mul_nonneg (by linarith) hf.le) hd
  have hp : 0 < (8*(j : ℝ)-2)*c := mul_pos (by linarith) hc
  have hh : 0 < 4*(2*(j : ℝ)-1)*e := by linarith
  by_contra hz
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (by linarith) (le_of_not_gt hz))) hh

theorem odd_positive_range (n : ℕ) (c d : ℕ → ℝ) (hc : ∀ j ≤ n, 0 < c j)
    (hd : 0 < d 1)
    (h : ∀ j, 1 ≤ j → j ≤ n → 4*(2*(j : ℝ)-1)*d (j+1) = (2*(j : ℝ)-2)*(4*(n : ℝ)*((n : ℝ)+1)-(2*(j : ℝ)-3)*(2*(j : ℝ)-1))*d j+(8*(j : ℝ)-2)*c j) :
    ∀ j, 1 ≤ j → j ≤ n+1 → 0 < d j := by
  intro j
  induction j with
  | zero => omega
  | succ j ih =>
    intro hj hn
    by_cases hz : j = 0
    · simpa [hz] using hd
    · exact odd_step_positive n j _ _ _ (by omega) (by omega) (hc j (by omega)) (ih (by omega) (by omega)).le (h j (by omega) (by omega))

theorem odd_factor_nonzero (n j : ℕ) :
    4*(n : ℝ)*((n : ℝ)+1)-(2*(j : ℝ)-3)*(2*(j : ℝ)-1) ≠ 0 := by
  intro h
  have hi : 4*(n : ℤ)*((n : ℤ)+1)-(2*(j : ℤ)-3)*(2*(j : ℤ)-1) = 0 := by exact_mod_cast h
  have hh : 4*((n : ℤ)*((n : ℤ)+1)-(j : ℤ)^2+2*(j : ℤ)) = 3 := by nlinarith [hi]
  omega

theorem odd_tail_nonzero (n j : ℕ) (d e : ℝ) (hj : 2 ≤ j) (hd : d ≠ 0)
    (h : 4*(2*(j : ℝ)-1)*e = (2*(j : ℝ)-2)*(4*(n : ℝ)*((n : ℝ)+1)-(2*(j : ℝ)-3)*(2*(j : ℝ)-1))*d) : e ≠ 0 := by
  have hjr : (2 : ℝ) ≤ j := by exact_mod_cast hj
  intro hz
  rw [hz, mul_zero] at h
  exact (mul_ne_zero (mul_ne_zero (by linarith) (odd_factor_nonzero n j)) hd) h.symm

theorem even_tail_zero (n : ℕ) (c : ℕ → ℝ)
    (h : ∀ j : ℕ, 2*((j : ℝ)+1)*c (j+1) = (2*(j : ℝ)+1)*((n : ℝ)*((n : ℝ)+1)-(j : ℝ)*((j : ℝ)+1))*c j) :
    ∀ k : ℕ, c (n+1+k) = 0 := by
  intro k
  induction k with
  | zero =>
    have hh := h n
    rw [sub_self, mul_zero, zero_mul] at hh
    have hp : (2*((n : ℝ)+1)) ≠ 0 := by positivity
    simpa using (mul_eq_zero.mp hh).resolve_left hp
  | succ k ih =>
    have hh := h (n+1+k)
    rw [ih, mul_zero] at hh
    exact (mul_eq_zero.mp hh).resolve_left (by positivity)

theorem odd_tail_persistence (n : ℕ) (hn : 1 ≤ n) (d : ℕ → ℝ) (hd : d (n+1) ≠ 0)
    (h : ∀ j : ℕ, n+1 ≤ j → 4*(2*(j : ℝ)-1)*d (j+1) = (2*(j : ℝ)-2)*(4*(n : ℝ)*((n : ℝ)+1)-(2*(j : ℝ)-3)*(2*(j : ℝ)-1))*d j) :
    ∀ k : ℕ, d (n+1+k) ≠ 0 := by
  intro k
  induction k with
  | zero => simpa using hd
  | succ k ih => exact odd_tail_nonzero n (n+1+k) _ _ (by omega) ih (h _ (by omega))

-- No simultaneous termination of the two normalized coefficient sequences.
theorem joint_nontermination (n : ℕ) (hn : 1 ≤ n) (c d : ℕ → ℝ)
    (hc : 0 < c 0) (hd : d 1 = c 0/2)
    (he : ∀ j : ℕ, 2*((j : ℝ)+1)*c (j+1) = (2*(j : ℝ)+1)*((n : ℝ)*((n : ℝ)+1)-(j : ℝ)*((j : ℝ)+1))*c j)
    (ho : ∀ j : ℕ, 1 ≤ j → 4*(2*(j : ℝ)-1)*d (j+1) = (2*(j : ℝ)-2)*(4*(n : ℝ)*((n : ℝ)+1)-(2*(j : ℝ)-3)*(2*(j : ℝ)-1))*d j+(8*(j : ℝ)-2)*c j) :
    ∀ j : ℕ, 1 ≤ j → d j ≠ 0 := by
  have hp := odd_positive_range n c d (even_positive_range n c hc (fun j _ => he j)) (by linarith) (fun j hj _ => ho j hj)
  intro j hj
  by_cases hle : j ≤ n+1
  · exact ne_of_gt (hp j hj hle)
  · have ht := odd_tail_persistence n hn d (ne_of_gt (hp (n+1) (by omega) (by omega)))
      (fun i hi => by
        have hz := even_tail_zero n c he (i-(n+1))
        have hiq : n+1+(i-(n+1)) = i := by omega
        rw [hiq] at hz
        simpa [hz] using ho i (show 1 ≤ i by omega)) (j-(n+1))
    have hje : n+1+(j-(n+1)) = j := by omega
    simpa [hje] using ht

-- Remove the normalization of the odd coefficient by dividing by its nonzero value.
theorem odd_coefficient_forced_zero (n : ℕ) (hn : 1 ≤ n) (c d : ℕ → ℝ) (v : ℝ)
    (hc : 0 < c 0) (hd : d 1 = v*c 0/2)
    (he : ∀ j : ℕ, 2*((j : ℝ)+1)*c (j+1) = (2*(j : ℝ)+1)*((n : ℝ)*((n : ℝ)+1)-(j : ℝ)*((j : ℝ)+1))*c j)
    (ho : ∀ j : ℕ, 1 ≤ j → 4*(2*(j : ℝ)-1)*d (j+1) = (2*(j : ℝ)-2)*(4*(n : ℝ)*((n : ℝ)+1)-(2*(j : ℝ)-3)*(2*(j : ℝ)-1))*d j+(8*(j : ℝ)-2)*v*c j)
    (N : ℕ) (hN : 1 ≤ N) (hz : d N = 0) : v = 0 := by
  by_contra hv
  let f : ℕ → ℝ := fun j => d j / v
  have hf : f 1 = c 0/2 := by
    dsimp [f]
    rw [hd]
    field_simp [hv]
  have hh : ∀ j : ℕ, 1 ≤ j → 4*(2*(j : ℝ)-1)*f (j+1) = (2*(j : ℝ)-2)*(4*(n : ℝ)*((n : ℝ)+1)-(2*(j : ℝ)-3)*(2*(j : ℝ)-1))*f j+(8*(j : ℝ)-2)*c j := by
    intro j hj
    dsimp [f]
    field_simp [hv]
    linear_combination ho j hj
  apply joint_nontermination n hn c f hc hf he hh N hN
  simp [f, hz]

-- Dust selection from the joint hierarchy, without a separate Frobenius hypothesis.
theorem dust_joint_selection (n : ℕ) (hn : 1 ≤ n) (c d : ℕ → ℝ) (D : ℝ) (hD : D ≠ 0)
    (hc : 0 < c 0) (hd : d 1 = (-D*(n : ℝ)*((n : ℝ)-1)/4)*c 0/2)
    (he : ∀ j : ℕ, 2*((j : ℝ)+1)*c (j+1) = (2*(j : ℝ)+1)*((n : ℝ)*((n : ℝ)+1)-(j : ℝ)*((j : ℝ)+1))*c j)
    (ho : ∀ j : ℕ, 1 ≤ j → 4*(2*(j : ℝ)-1)*d (j+1) = (2*(j : ℝ)-2)*(4*(n : ℝ)*((n : ℝ)+1)-(2*(j : ℝ)-3)*(2*(j : ℝ)-1))*d j+(8*(j : ℝ)-2)*(-D*(n : ℝ)*((n : ℝ)-1)/4)*c j)
    (N : ℕ) (hN : 1 ≤ N) (hz : d N = 0) : n = 1 := by
  have hv := odd_coefficient_forced_zero n hn c d _ hc hd he ho N hN hz
  by_contra hne
  exact FHTMS03.resonance_obstruction n (by omega) D hD (by rw [hv, zero_mul])

end FHTMS08

#print axioms FHTMS08.odd_initial
#print axioms FHTMS08.even_step_positive
#print axioms FHTMS08.even_positive_range
#print axioms FHTMS08.odd_factor_positive
#print axioms FHTMS08.odd_step_positive
#print axioms FHTMS08.odd_positive_range
#print axioms FHTMS08.odd_factor_nonzero
#print axioms FHTMS08.odd_tail_nonzero
#print axioms FHTMS08.even_tail_zero
#print axioms FHTMS08.odd_tail_persistence
#print axioms FHTMS08.joint_nontermination

#print axioms FHTMS08.odd_coefficient_forced_zero
#print axioms FHTMS08.dust_joint_selection

namespace FHTMS09

-- Coefficient operator for -b''' + 4 q b' + 2 q' b.
-- q has coefficients A, 0, U, v at exponents -2,-1,0,1.
-- b has coefficients c,x,y,d at exponents -p through -p+3.
def jetRHS (p A U v c x y d : ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (p*(p+1)*(p+2)*c-4*A*p*c-4*A*c,
   (p-1)*p*(p+1)*x-4*A*(p-1)*x-4*A*x,
   (p-2)*(p-1)*p*y-4*A*(p-2)*y-4*A*y-4*U*p*c,
   (p-3)*(p-2)*(p-1)*d-4*A*(p-3)*d-4*A*d-4*U*(p-1)*x+(2-4*p)*v*c)

theorem jet_even (p A U v c x y d : ℝ) :
    (jetRHS p A U v c x y d).1 = (p+1)*(p*(p+2)-4*A)*c := by
  unfold jetRHS
  ring

theorem jet_first_gap (p A U v c x y d : ℝ) :
    (jetRHS p A U v c x y d).2.1 = p*((p-1)*(p+1)-4*A)*x := by
  unfold jetRHS
  ring

theorem jet_odd (p A U v c y d : ℝ) :
    (jetRHS p A U v c 0 y d).2.2.2 =
      (p-2)*((p-3)*(p-1)-4*A)*d+(2-4*p)*v*c := by
  unfold jetRHS
  ring

-- Finite stationary hierarchy on four Laurent coefficients.
structure StationaryJet (A U v : ℝ) where
  c : ℕ → ℝ
  x : ℕ → ℝ
  y : ℕ → ℝ
  d : ℕ → ℝ
  leading : c 0 = 1
  gap : x 0 = 0
  odd : d 0 = 0
  balance : ∀ j : ℕ,
    (-8*((j : ℝ)+1)*c (j+1) = (jetRHS (2*(j : ℝ)) A U v (c j) (x j) (y j) (d j)).1) ∧
    (-4*(2*(j : ℝ)+1)*x (j+1) = (jetRHS (2*(j : ℝ)) A U v (c j) (x j) (y j) (d j)).2.1) ∧
    (-4*(2*(j : ℝ)-1)*d (j+1) = (jetRHS (2*(j : ℝ)) A U v (c j) (x j) (y j) (d j)).2.2.2)
  finite : ∃ N : ℕ, 1 ≤ N ∧ c N = 0 ∧ d N = 0

theorem stationary_gap {A U v : ℝ} (s : StationaryJet A U v) : ∀ j, s.x j = 0 := by
  intro j
  induction j with
  | zero => exact s.gap
  | succ j ih =>
    have h := (s.balance j).2.1
    rw [jet_first_gap, ih, mul_zero] at h
    have hn : -4*(2*(j : ℝ)+1) ≠ 0 := by
      have hj : 0 ≤ (j : ℝ) := by positivity
      linarith
    exact (mul_eq_zero.mp h).resolve_left hn

theorem stationary_even {A U v : ℝ} (s : StationaryJet A U v) (j : ℕ) :
    2*((j : ℝ)+1)*s.c (j+1) = (2*(j : ℝ)+1)*(A-(j : ℝ)*((j : ℝ)+1))*s.c j := by
  have h := (s.balance j).1
  rw [jet_even] at h
  linear_combination -h / 4

theorem stationary_odd {A U v : ℝ} (s : StationaryJet A U v) (j : ℕ) :
    4*(2*(j : ℝ)-1)*s.d (j+1) = (2*(j : ℝ)-2)*(4*A-(2*(j : ℝ)-3)*(2*(j : ℝ)-1))*s.d j+(8*(j : ℝ)-2)*v*s.c j := by
  have h := (s.balance j).2.2
  rw [stationary_gap s j, jet_odd] at h
  linear_combination -h

theorem stationary_initial {A U v : ℝ} (s : StationaryJet A U v) : s.d 1 = v*s.c 0/2 := by
  have h := stationary_odd s 0
  norm_num [s.odd] at h
  linarith

theorem stationary_integer (r U v : ℝ) (hr : 0 < r) (s : StationaryJet (r*(r+1)) U v) :
    ∃ n : ℕ, 0 < n ∧ r = (n : ℝ) := by
  obtain ⟨N,hN,hc,hd⟩ := s.finite
  let c : ℕ → ℂ := fun j => (s.c j : ℂ)
  have h0 : c 0 ≠ 0 := by simp [c, s.leading]
  have hz : c (N-1+1) = 0 := by
    have he : N-1+1 = N := by omega
    simp [c, he, hc]
  have hrec : ∀ j : ℕ, j ≤ N-1 → 2*((j : ℂ)+1)*c (j+1) =
      (2*(j : ℂ)+1)*((r : ℂ)*((r : ℂ)+1)-(j : ℂ)*((j : ℂ)+1))*c j := by
    intro j _
    dsimp [c]
    exact_mod_cast stationary_even s j
  obtain ⟨n,_,hn,he⟩ := FHTMS07.hierarchy_positive_mass r hr c (N-1) h0 hz hrec
  exact ⟨n,hn,he⟩

theorem stationary_odd_zero (n : ℕ) (hn : 0 < n) (U v : ℝ)
    (s : StationaryJet ((n : ℝ)*((n : ℝ)+1)) U v) : v = 0 := by
  obtain ⟨N,hN,hc,hd⟩ := s.finite
  refine FHTMS08.odd_coefficient_forced_zero n (by omega) s.c s.d v ?_ ?_ ?_ ?_ N hN hd
  · rw [s.leading]; norm_num
  · exact stationary_initial s
  · exact stationary_even s
  · intro j _
    simpa only [mul_assoc] using stationary_odd s j

theorem stationary_dust_selection (r U D : ℝ) (hr : 0 < r) (hD : D ≠ 0)
    (s : StationaryJet (r*(r+1)) U (-D*r*(r-1)/4)) : r = 1 := by
  obtain ⟨n,hn,he⟩ := stationary_integer r U _ hr s
  subst r
  have hv := stationary_odd_zero n hn U _ s
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hp : -D*(n : ℝ)*((n : ℝ)-1) = 0 := by linarith
  have hz := (mul_eq_zero.mp hp).resolve_left (mul_ne_zero (neg_ne_zero.mpr hD) (ne_of_gt hnr))
  linarith

end FHTMS09

#print axioms FHTMS09.jet_even
#print axioms FHTMS09.jet_first_gap
#print axioms FHTMS09.jet_odd
#print axioms FHTMS09.stationary_gap
#print axioms FHTMS09.stationary_even
#print axioms FHTMS09.stationary_odd
#print axioms FHTMS09.stationary_initial
#print axioms FHTMS09.stationary_integer
#print axioms FHTMS09.stationary_odd_zero
#print axioms FHTMS09.stationary_dust_selection

namespace FHTMS10

-- Actual complex differential reduction of the first order system.
theorem dirac_upper_derivative {M V u w : ℂ → ℂ} (k t : ℂ)
    (hM : HasDerivAt M (V t) t)
    (hu : HasDerivAt u (-Complex.I*M t*u t+k*w t) t)
    (hw : HasDerivAt w (-k*u t+Complex.I*M t*w t) t) :
    HasDerivAt (fun z => -Complex.I*M z*u z+k*w z)
      (-(k^2+M t^2+Complex.I*V t)*u t) t := by
  apply (((hM.const_mul (-Complex.I)).mul hu).add (hw.const_mul k)).congr_deriv
  linear_combination M t^2*u t*Complex.I_sq

theorem dirac_lower_derivative {M V u w : ℂ → ℂ} (k t : ℂ)
    (hM : HasDerivAt M (V t) t)
    (hu : HasDerivAt u (-Complex.I*M t*u t+k*w t) t)
    (hw : HasDerivAt w (-k*u t+Complex.I*M t*w t) t) :
    HasDerivAt (fun z => -k*u z+Complex.I*M z*w z)
      (-(k^2+M t^2-Complex.I*V t)*w t) t := by
  apply ((hu.const_mul (-k)).add ((hM.const_mul Complex.I).mul hw)).congr_deriv
  linear_combination M t^2*w t*Complex.I_sq

-- Companion commutator: the upper entry determines all entries.
theorem companion_first {a b : ℂ → ℂ} (t : ℂ)
    (hb : HasDerivAt b (-2*a t) t) : deriv b t = -2*a t := hb.deriv

theorem companion_second {a b c q : ℂ → ℂ} (t : ℂ)
    (ha : HasDerivAt a (c t-q t*b t) t) :
    HasDerivAt (fun z => -2*a z) (2*q t*b t-2*c t) t := by
  exact (ha.const_mul (-2)).congr_deriv (by ring)

set_option maxHeartbeats 2000000 in
theorem companion_third {a b c q Q : ℂ → ℂ} (t : ℂ)
    (hb : HasDerivAt b (-2*a t) t)
    (hc : HasDerivAt c (2*q t*a t) t)
    (hq : HasDerivAt q (Q t) t) :
    HasDerivAt (fun z => 2*q z*b z-2*c z)
      (4*q t*(-2*a t)+2*Q t*b t) t := by
  have hd := ((hq.mul hb).const_mul (2 : ℂ)).sub (hc.const_mul (2 : ℂ))
  have hf : (fun z : ℂ => 2*q z*b z-2*c z) =
      (fun z : ℂ => 2*(q z*b z)-2*c z) := by
    funext z
    ring
  rw [hf]
  exact hd.congr_deriv (by ring)

theorem companion_nontrivial {a b c q : ℂ → ℂ}
    (hb : b = 0) (h1 : ∀ t, HasDerivAt b (-2*a t) t)
    (h2 : ∀ t, HasDerivAt a (c t-q t*b t) t) : a = 0 ∧ c = 0 := by
  have ha : a = 0 := by
    funext t
    have h := (h1 t).deriv
    rw [hb] at h
    have hz : (0 : ℂ) = -2*a t := by simpa using h
    change a t = 0
    linear_combination hz / 2
  refine ⟨ha, ?_⟩
  funext t
  have h := (h2 t).deriv
  rw [ha, hb] at h
  simpa using h.symm

-- Reciprocal coordinate removes the quartic singularity in the energy law.
theorem reciprocal_energy (a v C D K L : ℂ) (ha : a ≠ 0)
    (h : v^2 = C+D*a-K*a^2-L*a^4) :
    (-v/a^2)^2 = C*(1/a)^4+D*(1/a)^3-K*(1/a)^2-L := by
  field_simp [ha]
  linear_combination h

theorem reciprocal_acceleration (a v C D K L : ℂ) (ha : a ≠ 0)
    (h : v^2 = C+D*a-K*a^2-L*a^4) :
    2*v^2/a^3-(D/2-K*a-2*L*a^3)/a^2 =
      2*C*(1/a)^3+3*D/2*(1/a)^2-K*(1/a) := by
  field_simp [ha]
  linear_combination 4*h

-- Complex jet extraction: the physical odd coefficient need not be real.
-- Projection onto its imaginary part preserves the coupled recursion.
theorem complex_gap_step (p A : ℝ) (x y : ℂ) (hx : x = 0)
    (hp : p+1 ≠ 0)
    (h : -4*((p : ℂ)+1)*y = (p : ℂ)*(((p : ℂ)-1)*((p : ℂ)+1)-4*(A : ℂ))*x) : y = 0 := by
  rw [hx, mul_zero] at h
  have hpC : (p : ℂ)+1 ≠ 0 := by exact_mod_cast hp
  exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero (by norm_num) hpC)

theorem complex_even_projection (j A : ℝ) (c e : ℂ)
    (h : 2*((j : ℂ)+1)*e = (2*(j : ℂ)+1)*((A : ℂ)-(j : ℂ)*((j : ℂ)+1))*c) :
    2*(j+1)*e.re = (2*j+1)*(A-j*(j+1))*c.re := by
  have hh := congrArg Complex.re h
  simpa [Complex.mul_re, Complex.add_re, Complex.sub_re] using hh

theorem complex_odd_projection (j A v : ℝ) (c d e : ℂ)
    (h : 4*(2*(j : ℂ)-1)*e = (2*(j : ℂ)-2)*(4*(A : ℂ)-(2*(j : ℂ)-3)*(2*(j : ℂ)-1))*d+
      (8*(j : ℂ)-2)*(Complex.I*(v : ℂ))*c) :
    4*(2*j-1)*e.im = (2*j-2)*(4*A-(2*j-3)*(2*j-1))*d.im+(8*j-2)*v*c.re := by
  have hh := congrArg Complex.im h
  simpa [Complex.mul_im, Complex.mul_re, Complex.add_im, Complex.sub_im,
    Complex.add_re, Complex.sub_re] using hh

theorem complex_initial_projection (v : ℝ) (c d : ℂ)
    (h : d = Complex.I*(v : ℂ)*c/2) : d.im = v*c.re/2 := by
  have hh : 2*d = Complex.I*(v : ℂ)*c := by linear_combination 2*h
  have hi := congrArg Complex.im hh
  simp [Complex.mul_im, Complex.mul_re] at hi
  linarith

-- The physical complex hierarchy implies the real joint selection theorem.
theorem complex_dust_selection (r D : ℝ) (hr : 0 < r) (hD : D ≠ 0)
    (c d : ℕ → ℂ) (N : ℕ) (hN : 1 ≤ N)
    (h0 : c 0 = 1) (hd0 : d 1 = Complex.I*((-D*r*(r-1)/4 : ℝ) : ℂ)*c 0/2)
    (hcN : c N = 0) (hdN : d N = 0)
    (he : ∀ j : ℕ, 2*((j : ℂ)+1)*c (j+1) =
      (2*(j : ℂ)+1)*(((r*(r+1) : ℝ) : ℂ)-(j : ℂ)*((j : ℂ)+1))*c j)
    (ho : ∀ j : ℕ, 1 ≤ j → 4*(2*(j : ℂ)-1)*d (j+1) =
      (2*(j : ℂ)-2)*(4*((r*(r+1) : ℝ) : ℂ)-(2*(j : ℂ)-3)*(2*(j : ℂ)-1))*d j+
      (8*(j : ℂ)-2)*(Complex.I*((-D*r*(r-1)/4 : ℝ) : ℂ))*c j) : r = 1 := by
  let v : ℝ := -D*r*(r-1)/4
  have hrec : ∀ j : ℕ, j ≤ N-1 → 2*((j : ℂ)+1)*c (j+1) =
      (2*(j : ℂ)+1)*((r : ℂ)*((r : ℂ)+1)-(j : ℂ)*((j : ℂ)+1))*c j := by
    intro j _
    simpa using he j
  have hzero : c (N-1+1) = 0 := by
    have hh : N-1+1 = N := by omega
    rw [hh, hcN]
  obtain ⟨n,_,hn,hrn⟩ := FHTMS07.hierarchy_positive_mass r hr c (N-1) (by simp [h0]) hzero hrec
  have hv : v = 0 := by
    refine FHTMS08.odd_coefficient_forced_zero n (by omega) (fun j => (c j).re)
      (fun j => (d j).im) v ?_ ?_ ?_ ?_ N hN ?_
    · simp [h0]
    · exact complex_initial_projection v (c 0) (d 1) hd0
    · intro j
      have hh := complex_even_projection (j : ℝ) (r*(r+1)) (c j) (c (j+1)) (by simpa using he j)
      simpa [hrn] using hh
    · intro j hj
      have hh := complex_odd_projection (j : ℝ) (r*(r+1)) v (c j) (d j) (d (j+1)) (by simpa [v] using ho j hj)
      simpa [hrn, mul_assoc] using hh
    · simp [hdN]
  exact FHTMS02.mass_ratio_selection D r hD hr (by dsimp [v] at hv; linarith)

end FHTMS10

#print axioms FHTMS10.dirac_upper_derivative
#print axioms FHTMS10.dirac_lower_derivative
#print axioms FHTMS10.companion_first
#print axioms FHTMS10.companion_second
#print axioms FHTMS10.companion_third
#print axioms FHTMS10.companion_nontrivial
#print axioms FHTMS10.reciprocal_energy
#print axioms FHTMS10.reciprocal_acceleration
#print axioms FHTMS10.complex_gap_step
#print axioms FHTMS10.complex_even_projection
#print axioms FHTMS10.complex_odd_projection
#print axioms FHTMS10.complex_initial_projection
#print axioms FHTMS10.complex_dust_selection

namespace FHTMS11
open FHTN108HochstadtNormalForm
open Polynomial
open scoped Matrix.Norms.L2Operator

noncomputable def dustP (M : ℝ → ℝ) (d : ℝ) (t : ℝ) : Polynomial ℝ :=
  monomial 2 (M t) - C (d/4)
noncomputable def dustQ (V : ℝ → ℝ) (t : ℝ) : Polynomial ℝ :=
  monomial 1 (-V t/2)
noncomputable def dustR (M : ℝ → ℝ) (K : ℝ) (t : ℝ) : Polynomial ℝ :=
  monomial 3 1 - monomial 1 (M t^2/2+K/4)

set_option maxHeartbeats 2000000 in
theorem dust_family {M V : ℝ → ℝ} {T : ℝ} (K d : ℝ)
    (hM : FHTLSeries.Smooth M) (hV : FHTLSeries.Smooth V)
    (hp : Function.Periodic M T) (hv : Function.Periodic V T)
    (da : ∀ t, HasDerivAt M (V t) t)
    (dv : ∀ t, HasDerivAt V (d-K*M t-2*M t^3) t) :
    BlochFamily M T 3 (dustP M d) (dustQ V) (dustR M K) := by
  constructor
  · intro t
    refine ⟨Polynomial.natDegree_le_iff_coeff_eq_zero.2 ?_,
      Polynomial.natDegree_le_iff_coeff_eq_zero.2 ?_,
      Polynomial.natDegree_le_iff_coeff_eq_zero.2 ?_⟩
    all_goals
      intro i hi
      have h0 : i ≠ 0 := by omega
      have h1 : i ≠ 1 := by omega
      have h2 : i ≠ 2 := by omega
      have h3 : i ≠ 3 := by omega
      simp [dustP, dustQ, dustR, Polynomial.coeff_monomial, Polynomial.coeff_C,
        h0, h1, h2, h3]
  · intro i
    by_cases h0 : i = 0
    · subst i
      simpa [dustP, dustQ, dustR, Polynomial.coeff_monomial, Polynomial.coeff_C] using
        (show FHTLSeries.Smooth (fun _ : ℝ => -(d/4)) ∧
          FHTLSeries.Smooth (fun _ : ℝ => 0) ∧ FHTLSeries.Smooth (fun _ : ℝ => 0) from
          ⟨contDiff_const, contDiff_const, contDiff_const⟩)
    by_cases h1 : i = 1
    · subst i
      simpa [dustP, dustQ, dustR, Polynomial.coeff_monomial, Polynomial.coeff_C] using
        (show FHTLSeries.Smooth (fun _ : ℝ => 0) ∧
          FHTLSeries.Smooth (fun t => -V t/2) ∧
          FHTLSeries.Smooth (fun t => -(M t^2/2+K/4)) from
          ⟨contDiff_const, hV.neg.div_const _, (((hM.pow 2).div_const _).add contDiff_const).neg⟩)
    by_cases h2 : i = 2
    · subst i
      simpa [dustP, dustQ, dustR, Polynomial.coeff_monomial, Polynomial.coeff_C] using
        (show FHTLSeries.Smooth M ∧ FHTLSeries.Smooth (fun _ : ℝ => 0) ∧
          FHTLSeries.Smooth (fun _ : ℝ => 0) from ⟨hM, contDiff_const, contDiff_const⟩)
    by_cases h3 : i = 3
    · subst i
      simpa [dustP, dustQ, dustR, Polynomial.coeff_monomial, Polynomial.coeff_C] using
        (show FHTLSeries.Smooth (fun _ : ℝ => 0) ∧ FHTLSeries.Smooth (fun _ : ℝ => 0) ∧
          FHTLSeries.Smooth (fun _ : ℝ => 1) from ⟨contDiff_const, contDiff_const, contDiff_const⟩)
    simp [dustP, dustQ, dustR, Polynomial.coeff_monomial, Polynomial.coeff_C,
      h0, h1, h2, h3, contDiff_const]
  · intro t
    simp [dustP, hp t]
  · intro t
    simp [dustQ, hv t]
  · intro t
    simp [dustR, hp t]
  · intro k t
    have ep (u : ℝ) : (dustP M d u).eval k = M u*k^2-d/4 := by
      simp [dustP, Polynomial.eval_monomial]
    have eq (u : ℝ) : (dustQ V u).eval k = -V u*k/2 := by
      simp [dustQ, Polynomial.eval_monomial]; ring
    have er (u : ℝ) : (dustR M K u).eval k = k^3-(M u^2/2+K/4)*k := by
      simp [dustR, Polynomial.eval_monomial]; ring
    simpa only [ep, eq, er] using FHTMS02.cubic_bloch K d k t (da t) (dv t)

-- Common real roots are removed by the verified FHT normalization construction.
theorem dust_normalized {M V : ℝ → ℝ} {T : ℝ} (K d : ℝ) (hd : d ≠ 0)
    (hT : 0 < T) (hM : FHTLSeries.Smooth M) (hV : FHTLSeries.Smooth V)
    (hp : Function.Periodic M T) (hv : Function.Periodic V T)
    (da : ∀ t, HasDerivAt M (V t) t)
    (dv : ∀ t, HasDerivAt V (d-K*M t-2*M t^3) t) :
    Nonempty (FHTN66PolynomialDecay.NormalizedInvariant M T) := by
  obtain ⟨G⟩ := FHTKClosure.physical_flow_certificate M T hT hM.continuous hp
  have hf := dust_family K d hM hV hp hv da dv
  have hn : 0 < nrm (dustP M d) (dustQ V) (dustR M K) 0 0 := by
    have hd4 : -(d/4) ≠ 0 := by
      intro h
      apply hd
      linarith
    have hh : 0 < (-(d/4))^2 := by positivity
    simpa [nrm, dustP, dustQ, dustR, Polynomial.eval_monomial] using hh
  obtain ⟨N,P,Q,R,h,hpos⟩ := positive_family 3 _ _ _ hf ⟨0,hn⟩
  exact to_normalized G h hpos

-- This is the actual all-length Floquet transfer, not a new hypothesis.
theorem dust_all_lengths {M V : ℝ → ℝ} {T : ℝ} (K d τ : ℝ) (hd : d ≠ 0)
    (hT : 0 < T) (hτ : 0 < τ) (hM : FHTLSeries.Smooth M) (hV : FHTLSeries.Smooth V)
    (hp : Function.Periodic M T) (hv : Function.Periodic V T)
    (da : ∀ t, HasDerivAt M (V t) t)
    (dv : ∀ t, HasDerivAt V (d-K*M t-2*M t^3) t) :
    FHTN68LemniscatePicard.AllLengths M T τ := by
  obtain ⟨I⟩ := dust_normalized K d hd hT hM hV hp hv da dv
  obtain ⟨F⟩ := FHTLReference.reference_exists M hM T τ hT hτ hp
  exact ⟨I.inv.flow, F, fun θ l => ⟨_, FHTN66PolynomialDecay.normalized_periodic_state hM I τ hτ F θ l⟩⟩

-- The reverse direction is independent of the radiation equation.
theorem all_lengths_normalized {M : ℝ → ℝ} {T τ : ℝ}
    (hT : 0 < T) (hτ : 0 < τ) (hM : FHTLSeries.Smooth M)
    (hp : Function.Periodic M T) (h : FHTN68LemniscatePicard.AllLengths M T τ) :
    Nonempty (FHTN66PolynomialDecay.NormalizedInvariant M T) := by
  obtain ⟨G,F,hall⟩ := h
  exact admissible_integrable hM hT hp G τ hτ F (fun _ => 0) (fun l _ => hall _ l)

end FHTMS11
#print axioms FHTMS11.dust_family
#print axioms FHTMS11.dust_normalized
#print axioms FHTMS11.dust_all_lengths
#print axioms FHTMS11.all_lengths_normalized

namespace FHTMS11
open FHTN109LemniscateBridge
open Polynomial

noncomputable def dustW (C0 D K L : ℝ) : Polynomial ℝ :=
  C C0 + C D * X - C K * X^2 - C L * X^4
noncomputable def dustW1 (D K L : ℝ) : Polynomial ℝ :=
  C (D/2) - C K * X - C (2*L) * X^3

theorem dust_orbit_derivative {a v : ℝ → ℝ} (C0 D K L : ℝ)
    (da : ∀ t, HasDerivAt a (v t) t)
    (dv : ∀ t, HasDerivAt v (D/2-K*a t-2*L*a t^3) t)
    (fr : ∀ t, v t^2 = C0+D*a t-K*a t^2-L*a t^4)
    (g : Pr) (t : ℝ) :
    HasDerivAt (orbEv a v g) (orbEv a v (orbD (dustW C0 D K L) (dustW1 D K L) g) t) t := by
  apply orbEv_deriv da _ _ g t
  · intro s
    simpa [dustW1, mul_assoc] using dv s
  · intro s
    simpa [dustW] using fr s

theorem dust_orbit_injective {a v : ℝ → ℝ} (C0 D K L : ℝ)
    (fr : ∀ t, v t^2 = C0+D*a t-K*a t^2-L*a t^4)
    (hr : (Set.range a).Infinite)
    (hW : {x : ℝ | C0+D*x-K*x^2-L*x^4 < 0}.Infinite)
    {g : Pr} (h : ∀ t, orbEv a v g t = 0) : g = 0 := by
  apply orbEv_inj (W := dustW C0 D K L) _ hr _ h
  · intro t
    simpa [dustW] using fr t
  · simpa [dustW] using hW

end FHTMS11
#print axioms FHTMS11.dust_orbit_derivative
#print axioms FHTMS11.dust_orbit_injective

namespace FHTMS12

-- GLT energy calculation, extended to the dust term.
theorem dust_kdv_energy (a v C K L D : ℝ)
    (h : v^2 = C+D*a-K*a^2-L*a^4) :
    (-4*L*a*v)^2 = 2*(-2*L*a^2)^3-4*K*(-2*L*a^2)^2
      -8*L*C*(-2*L*a^2)+16*L^2*D*a^3 := by
  calc
    (-4*L*a*v)^2 = 16*L^2*a^2*v^2 := by ring
    _ = 16*L^2*a^2*(C+D*a-K*a^2-L*a^4) := by rw [h]
    _ = _ := by ring

theorem dust_kdv_obstruction (a v C K L D : ℝ)
    (ha : a ≠ 0) (hL : L ≠ 0) (hD : D ≠ 0)
    (h : v^2 = C+D*a-K*a^2-L*a^4) :
    (-4*L*a*v)^2 ≠ 2*(-2*L*a^2)^3-4*K*(-2*L*a^2)^2
      -8*L*C*(-2*L*a^2) := by
  intro he
  have hh := dust_kdv_energy a v C K L D h
  have hz : 16*L^2*D*a^3 = 0 := by linarith
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hL)) hD) (pow_ne_zero 3 ha)) hz

-- Regular reciprocal equation at a complex crossing.
theorem crossing_acceleration (C D K : ℂ) (b : ℂ) (hb : b = 0) :
    2*C*b^3+3*D/2*b^2-K*b = 0 := by simp [hb]

theorem crossing_velocity (C D K L w : ℂ)
    (h : w^2 = C*0^4+D*0^3-K*0^2-L) : w^2 = -L := by
  simpa using h

-- Coefficient identities from the regular reciprocal ODE.
theorem reciprocal_cubic (K s c : ℂ) (h : 6*c = -K*s) :
    c = -K*s/6 := by linear_combination h/6

theorem reciprocal_quartic (D s c : ℂ) (h : 12*c = 3*D/2*s^2) :
    c = D*s^2/8 := by linear_combination h/12

theorem inverse_jet_constant (s u : ℂ) (hs : s ≠ 0) (h : s*u = 0) : u = 0 :=
  (mul_eq_zero.mp h).resolve_left hs

theorem inverse_jet_linear (s c u : ℂ) (hs : s ≠ 0)
    (h : s*u+c/s = 0) : u = -c/s^2 := by
  apply (eq_div_iff (pow_ne_zero 2 hs)).2
  field_simp [hs] at h
  linear_combination h

theorem inverse_jet_quadratic (s c u D : ℂ) (hs : s ≠ 0)
    (h : s*u+c/s = 0) (hc : c = D*s^2/8) : u = -D/8 := by
  have hh := inverse_jet_linear s c u hs h
  rw [hc] at hh
  calc
    u = -(D*s^2/8)/s^2 := hh
    _ = -D/8 := by field_simp [hs]

end FHTMS12
#print axioms FHTMS12.dust_kdv_energy
#print axioms FHTMS12.dust_kdv_obstruction
#print axioms FHTMS12.crossing_acceleration
#print axioms FHTMS12.crossing_velocity
#print axioms FHTMS12.reciprocal_cubic
#print axioms FHTMS12.reciprocal_quartic
#print axioms FHTMS12.inverse_jet_constant
#print axioms FHTMS12.inverse_jet_linear
#print axioms FHTMS12.inverse_jet_quadratic

namespace FHTMS13
open MeasureTheory FHTLSeries FHTLCompletion FHTN12A FHTN13E FHTN13F FHTNTorusLattice
open scoped Matrix.Norms.L2Operator

-- Construct the reference certificate rather than assuming it exists.
theorem dust_reference_geometry {M : ℝ → ℝ} {T τ : ℝ}
    (hM : Smooth M) (hT : 0<T) (hτ : 0<τ) (hp : Function.Periodic M T) :
    ∃ G : GeneralCertificate M T τ,
      (∀ e : FHTN7.PSpace ≃L[ℝ] FHTN12A.E,
        matrixWavefront e (FHTN4Position.referencePosition G)=geometricRelation e) ∧
      (∀ (θ : Shift) (hθ : ∀ j, |θ j|≤1) (l : ℝ) (hl : 0<l)
        (e : FHTN7.PSpace ≃L[ℝ] FHTN12A.E),
        matrixWavefront e (FHTN11.reference θ hθ l hl G)=torusGeometricRelation l e) := by
  obtain ⟨G⟩ := general_analytic_completion M hM T τ hT hτ hp
  exact ⟨G, fun e => FHTN23H.continuum_reference_geometric_hadamard G hM hT hp e,
    fun θ hθ l hl e => FHTN23H.torus_reference_geometric_hadamard G hM hT hp θ hθ l hl e⟩

-- The same normalized invariant works for every order and every torus.
theorem dust_uniform_rapid {M V : ℝ → ℝ} {T τ : ℝ} (K d : ℝ)
    (hd : d ≠ 0) (hT : 0<T) (hτ : 0<τ) (hM : Smooth M) (hV : Smooth V)
    (hp : Function.Periodic M T) (hv : Function.Periodic V T)
    (da : ∀ t, HasDerivAt M (V t) t)
    (dv : ∀ t, HasDerivAt V (d-K*M t-2*M t^3) t) :
    ∃ (I : FHTN66PolynomialDecay.NormalizedInvariant M T)
      (F : FHTKClosure.FlowCertificate (FHTLReference.auxMass M τ) 0),
      ∀ N : ℕ, ∃ K C : ℝ, 1≤K ∧ 0≤C ∧ ∀ k>K,
        ‖FHTKClosure.algebraicProjector I.inv.P I.inv.Q I.inv.R k 0-FHTLReference.reference F k‖ ≤ C*(k⁻¹)^N := by
  obtain ⟨I⟩ := FHTMS11.dust_normalized K d hd hT hM hV hp hv da dv
  obtain ⟨F⟩ := FHTLReference.reference_exists M hM T τ hT hτ hp
  exact ⟨I,F,FHTN66PolynomialDecay.normalized_reference_rapid hM I τ hτ F⟩

end FHTMS13
#print axioms FHTMS13.dust_reference_geometry
#print axioms FHTMS13.dust_uniform_rapid

namespace FHTMS14

-- Local reciprocal chart: analytic regularity is an explicit input.
theorem reciprocal_meromorphic (b : ℂ → ℂ) (z : ℂ)
    (hb : AnalyticAt ℂ b z) : MeromorphicAt (fun t => 1/b t) z := by
  exact LemScalar.crossing_meromorphic_quotient b (fun _ => 1) z hb analyticAt_const

theorem reciprocal_simple_crossing (b : ℂ → ℂ) (z w L : ℂ)
    (hL : L ≠ 0) (hb : HasDerivAt b w z) (hw : w^2 = -L) : deriv b z ≠ 0 := by
  rw [hb.deriv]
  intro h
  rw [h] at hw
  exact hL (by linear_combination hw)

-- Energy conservation for the regular complex reciprocal equation.
theorem reciprocal_energy_derivative {b w : ℂ → ℂ} (C D K L z : ℂ)
    (hb : HasDerivAt b (w z) z)
    (hw : HasDerivAt w (2*C*b z^3+3*D/2*b z^2-K*b z) z) :
    HasDerivAt (fun t => w t^2-C*b t^4-D*b t^3+K*b t^2+L) 0 z := by
  exact (((((hw.pow 2).sub ((hb.pow 4).const_mul C)).sub
    ((hb.pow 3).const_mul D)).add ((hb.pow 2).const_mul K)).add_const L).congr_deriv (by ring)

-- Inverse Laurent coefficient and Miura odd coefficient, in one calculation.
theorem dust_miura_odd (s c u D r : ℂ) (hs : s ≠ 0)
    (h : s*u+c/s = 0) (hc : c = D*s^2/8) :
    2*r^2*u-2*r*u = -D*r*(r-1)/4 := by
  rw [FHTMS12.inverse_jet_quadratic s c u D hs h hc]
  ring

end FHTMS14
#print axioms FHTMS14.reciprocal_meromorphic
#print axioms FHTMS14.reciprocal_simple_crossing
#print axioms FHTMS14.reciprocal_energy_derivative
#print axioms FHTMS14.dust_miura_odd

namespace FHTMS15
open MeasureTheory FHTLSeries FHTLCompletion FHTN12A FHTN13E FHTN13F FHTNTorusLattice
open FHTNTorusFourier FHTN3Wavefront
open scoped Matrix.Norms.L2Operator

-- Sampling a single rapidly decaying difference at every length.
theorem uniform_to_sample {M : ℝ → ℝ} {T τ : ℝ} (G : GeneralCertificate M T τ)
    (h : ∀ N : ℕ, ∃ K C : ℝ, 1≤K ∧ 0≤C ∧ ∀ k>K,
      ‖FHTMResonance.selected G k-FHTMResonance.reference G k‖ ≤ C*(k⁻¹)^N)
    (θ : Shift) (l : ℝ) : RapidSample G θ l := by
  intro N
  obtain ⟨K,C,hK,hC,hN⟩ := h N
  exact ⟨K,C,hK,hC,fun m hm => hN _ hm⟩

-- Smooth physical coefficients and geometric wavefront equality for the same certificate.
theorem uniform_geometric_torus {M : ℝ → ℝ} {T τ : ℝ} (G : GeneralCertificate M T τ)
    (hM : Smooth M) (hT : 0<T) (hp : Function.Periodic M T)
    (h : ∀ N : ℕ, ∃ K C : ℝ, 1≤K ∧ 0≤C ∧ ∀ k>K,
      ‖FHTMResonance.selected G k-FHTMResonance.reference G k‖ ≤ C*(k⁻¹)^N)
    (θ : Shift) (hθ : ∀ j, |θ j|≤1) (l : ℝ) (hl : 0<l)
    (e : FHTN7.PSpace ≃L[ℝ] FHTN12A.E) :
    FHTNTorusCriterion.SmoothPhysicalCoefficients G θ l ∧
    matrixWavefront e (FHTN11.chosen θ hθ l hl G)=torusGeometricRelation l e := by
  have hR := uniform_to_sample G h θ l
  exact ⟨FHTNTorusCriterion.rapid_to_smooth G θ hθ l hl hR hM hT hp,
    FHTN23H.torus_chosen_geometric_hadamard G hM hT hp θ hθ l hl hR e⟩

-- QAR AX79 proof, in the general Dirac coordinate space of FHT.
theorem smooth_difference_wavefront {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    (W V : TemperedDistribution X ℂ) (K : X → ℂ)
    (hK : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) K) (h : SmoothDifference W V K) :
    wavefront W = wavefront V := by
  ext p
  change (p.2 ≠ 0 ∧ ¬ RegularAt W p.1 p.2) ↔ (p.2 ≠ 0 ∧ ¬ RegularAt V p.1 p.2)
  rw [regularAt_smooth_transfer W V K hK h]

end FHTMS15
#print axioms FHTMS15.uniform_to_sample
#print axioms FHTMS15.uniform_geometric_torus
#print axioms FHTMS15.smooth_difference_wavefront

namespace FHTMS16
open Filter Topology
set_option maxHeartbeats 2000000

theorem complex_local_primitive (g : ℂ → ℂ) (z : ℂ) (hg : AnalyticAt ℂ g z) :
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F z ∧ F z=0 ∧ ∀ᶠ w in 𝓝 z, HasDerivAt F (g w) w := by
  have hd : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ g w :=
    (Complex.analyticAt_iff_eventually_differentiableAt).1 hg
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.1 hd
  have hdiff : DifferentiableOn ℂ g (Metric.ball z ε) := fun w hw => (hball hw).differentiableWithinAt
  obtain ⟨F,hF⟩ := hdiff.isExactOn_ball
  have hFa : AnalyticAt ℂ F z := (Complex.analyticAt_iff_eventually_differentiableAt).2 (by
    filter_upwards [Metric.ball_mem_nhds z hε] with w hw
    exact (hF w hw).differentiableAt)
  refine ⟨fun w => F w-F z,hFa.sub analyticAt_const,sub_self _,?_⟩
  filter_upwards [Metric.ball_mem_nhds z hε] with w hw
  exact (hF w hw).sub_const (F z)

/-- The actual local analytic inverse, with both inverse identities. -/
theorem complex_local_inverse (F : ℂ → ℂ) (z : ℂ) (hF : AnalyticAt ℂ F z) (hd : deriv F z≠0) :
    ∃ A : ℂ → ℂ, AnalyticAt ℂ A (F z) ∧ A (F z)=z ∧
      (∀ᶠ x in 𝓝 z, A (F x)=x) ∧ (∀ᶠ w in 𝓝 (F z), F (A w)=w) := by
  have hs : HasStrictDerivAt F (deriv F z) z := by
    exact (show ContDiffAt ℂ 1 F z from hF.contDiffAt).hasStrictDerivAt hF.differentiableAt.hasDerivAt (by norm_num)
  let e := ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 (deriv F z) hd)
  have hf : HasStrictFDerivAt F (e : ℂ →L[ℂ] ℂ) z := by
    exact hs.hasStrictFDerivAt
  let H := hf.toOpenPartialHomeomorph F
  have hz : z ∈ H.source := hf.mem_toOpenPartialHomeomorph_source
  have hH : (H : ℂ → ℂ) = F := by rfl
  have hFa : AnalyticAt ℂ (H : ℂ → ℂ) z := by rw [hH]; exact hF
  have hder : fderiv ℂ (H : ℂ → ℂ) z = (e : ℂ →L[ℂ] ℂ) := by rw [hH]; exact hf.hasFDerivAt.fderiv
  have hA : AnalyticAt ℂ (H.symm : ℂ → ℂ) (F z) := by
    have hh : AnalyticAt ℂ (H.symm : ℂ → ℂ) (H z) := by
      exact H.analyticAt_symm' hz hFa hder
    simpa only [hH] using hh
  let A : ℂ → ℂ := H.symm
  have hl : ∀ᶠ x in 𝓝 z, A (F x) = x := hf.eventually_left_inverse
  have hr : ∀ᶠ w in 𝓝 (F z), F (A w) = w := hf.eventually_right_inverse
  have hAt : A (F z) = z := H.left_inv hz
  exact ⟨A, hA, hAt, hl, hr⟩

/-- A square root germ with a prescribed nonzero initial value. -/
theorem complex_local_square_root (g : ℂ → ℂ) (z r : ℂ) (hg : AnalyticAt ℂ g z)
    (hr : r≠0) (hval : r^2=g z) :
    ∃ R : ℂ → ℂ, AnalyticAt ℂ R z ∧ R z=r ∧ (∀ᶠ w in 𝓝 z, (R w)^2=g w) := by
  let F := fun w : ℂ => w^2
  have hFa : AnalyticAt ℂ F r := analyticAt_id.pow 2
  have hFd : HasDerivAt F (2*r) r := ((hasDerivAt_id r).pow 2).congr_deriv (by simp)
  have hn : deriv F r≠0 := by rw [hFd.deriv]; exact mul_ne_zero (by norm_num) hr
  obtain ⟨A,hA,hA0,_,hR⟩ := complex_local_inverse F r hFa hn
  have he : F r=g z := hval
  rw [he] at hA hA0 hR
  refine ⟨fun w => A (g w),hA.comp hg,hA0,?_⟩
  exact hg.continuousAt.tendsto.eventually hR

/-- Transfer equality of germs to equality of germs at every nearby point. -/
theorem complex_eventually_local_eq (f g : ℂ → ℂ) (z : ℂ) (h : f =ᶠ[𝓝 z] g) :
    ∀ᶠ w in 𝓝 z, f =ᶠ[𝓝 w] g := by
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.1 h
  filter_upwards [Metric.ball_mem_nhds z hε] with w hw
  filter_upwards [Metric.isOpen_ball.mem_nhds hw] with x hx
  exact hball hx

/-- Differentiate a square-root identity in a whole neighbourhood, not only at its centre. -/
theorem complex_square_root_jet (R g d : ℂ → ℂ) (z : ℂ) (hR : AnalyticAt ℂ R z) (hr : R z≠0)
    (hs : (fun w => (R w)^2) =ᶠ[𝓝 z] g) (hd : ∀ᶠ w in 𝓝 z, HasDerivAt g (d w) w) :
    ∀ᶠ w in 𝓝 z, HasDerivAt R (d w/(2*R w)) w := by
  have hRd := (Complex.analyticAt_iff_eventually_differentiableAt).1 hR
  have hn : ∀ᶠ w in 𝓝 z, R w≠0 := hR.continuousAt.eventually_ne hr
  filter_upwards [hRd,hn,complex_eventually_local_eq (fun w => (R w)^2) g z hs,hd] with w hw hn' he hd'
  have hD : HasDerivAt R (deriv R w) w := hw.hasDerivAt
  have hpow : HasDerivAt (fun x => (R x)^2) (2*R w*deriv R w) w := (hD.pow 2).congr_deriv (by simp)
  have hpow' := hpow.congr_of_eventuallyEq he.symm
  have hEq : 2*R w*deriv R w=d w := hpow'.unique hd'
  apply hD.congr_deriv
  apply (eq_div_iff (mul_ne_zero (by norm_num) hn')).2
  calc
    deriv R w*(2*R w)=2*R w*deriv R w := by ring
    _=d w := hEq

/-- Construct a local analytic reciprocal crossing from v0² = -L. -/
theorem reciprocal_crossing (C D K L v0 : ℂ) (hv0 : v0≠0) (hC : v0^2= -L) :
    ∃ A V : ℂ → ℂ, AnalyticAt ℂ A 0 ∧ AnalyticAt ℂ V 0 ∧ A 0=0 ∧ V 0=v0 ∧
      (∀ᶠ z in 𝓝 (0:ℂ), HasDerivAt A (V z) z ∧
        HasDerivAt V (2*C*(A z)^3+3*D/2*(A z)^2-K*A z) z ∧ (V z)^2=C*(A z)^4+D*(A z)^3-K*(A z)^2-L) := by
  let g := fun w : ℂ => C*w^4+D*w^3-K*w^2-L
  have hg : AnalyticAt ℂ g 0 := (((analyticAt_const.mul (analyticAt_id.pow 4)).add (analyticAt_const.mul (analyticAt_id.pow 3))).sub (analyticAt_const.mul (analyticAt_id.pow 2))).sub analyticAt_const
  have hval : v0^2=g 0 := by simpa [g] using hC
  obtain ⟨R,hR,hR0,hRs⟩ := complex_local_square_root g 0 v0 hg hv0 hval
  have hRn : R 0≠0 := by rw [hR0]; exact hv0
  have hRi : AnalyticAt ℂ (fun w => (R w)⁻¹) 0 := hR.inv hRn
  obtain ⟨F,hFa,hF0,hF'⟩ := complex_local_primitive (fun w => (R w)⁻¹) 0 hRi
  have hF00 := Filter.Eventually.self_of_nhds hF'
  have hd : deriv F 0≠0 := by rw [hF00.deriv]; exact inv_ne_zero hRn
  obtain ⟨A,hA,hA0,_,hAr⟩ := complex_local_inverse F 0 hFa hd
  rw [hF0] at hA hA0 hAr
  let V := fun z => R (A z)
  have hRa : AnalyticAt ℂ R (A 0) := by rwa [hA0]
  have hVa : AnalyticAt ℂ V 0 := hRa.comp hA
  have hA' := (Complex.analyticAt_iff_eventually_differentiableAt).1 hA
  have hAt : Tendsto A (𝓝 (0:ℂ)) (𝓝 (0:ℂ)) := by simpa [hA0] using hA.continuousAt.tendsto
  have hFn : ∀ᶠ z in 𝓝 (0:ℂ), HasDerivAt F (V z)⁻¹ (A z) := hAt.eventually hF'
  have hV0 : V 0=v0 := by simp [V,hA0,hR0]
  have hVn : ∀ᶠ z in 𝓝 (0:ℂ), V z≠0 := hVa.continuousAt.eventually_ne (by rw [hV0]; exact hv0)
  have hAe : (fun z => F (A z)) =ᶠ[𝓝 (0:ℂ)] id := hAr
  have hAder : ∀ᶠ z in 𝓝 (0:ℂ), HasDerivAt A (V z) z := by
    filter_upwards [hA',hFn,hVn,complex_eventually_local_eq (fun z => F (A z)) id 0 hAe] with z hz hf hn he
    have ha := hz.hasDerivAt
    have hcomp := hf.comp z ha
    have hi := hcomp.congr_of_eventuallyEq he.symm
    have heq := hi.unique (hasDerivAt_id z)
    apply ha.congr_deriv
    calc
      deriv A z=V z*((V z)⁻¹*deriv A z) := by rw [← mul_assoc,mul_inv_cancel₀ hn,one_mul]
      _=V z := by rw [heq,mul_one]
  have hRder : ∀ᶠ w in 𝓝 (0:ℂ), HasDerivAt R ((4*C*w^3+3*D*w^2-2*K*w)/(2*R w)) w := by
    apply complex_square_root_jet R g (fun w => 4*C*w^3+3*D*w^2-2*K*w) 0 hR hRn hRs
    filter_upwards [] with w
    have h := (((((hasDerivAt_id w).pow 4).const_mul C).add (((hasDerivAt_id w).pow 3).const_mul D)).sub (((hasDerivAt_id w).pow 2).const_mul K)).sub_const L
    exact h.congr_deriv (by norm_num; ring)
  have hRe : ∀ᶠ z in 𝓝 (0:ℂ), HasDerivAt R ((4*C*(A z)^3+3*D*(A z)^2-2*K*A z)/(2*V z)) (A z) := hAt.eventually hRder
  have hFried : ∀ᶠ z in 𝓝 (0:ℂ), (V z)^2=C*(A z)^4+D*(A z)^3-K*(A z)^2-L := hAt.eventually hRs
  refine ⟨A,V,hA,hVa,hA0,hV0,?_⟩
  filter_upwards [hAder,hRe,hVn,hFried] with z ha hv hn hf
  refine ⟨ha,?_,hf⟩
  apply (hv.comp z ha).congr_deriv
  field_simp [hn]
  ring


end FHTMS16
#print axioms FHTMS16.complex_local_primitive
#print axioms FHTMS16.complex_local_inverse
#print axioms FHTMS16.complex_local_square_root
#print axioms FHTMS16.complex_eventually_local_eq
#print axioms FHTMS16.complex_square_root_jet
#print axioms FHTMS16.reciprocal_crossing

namespace FHTMS18
open MeasureTheory FHTLSeries FHTLCompletion FHTN12A FHTN13E FHTN13F FHTNTorusLattice
open FHTN108HochstadtNormalForm
open scoped Matrix.Norms.L2Operator

-- Construct the invariant using the very flow in the geometric certificate.
theorem dust_geometric_rapid {M V : ℝ → ℝ} {T τ : ℝ} (K d : ℝ)
    (hd : d ≠ 0) (hτ : 0<τ) (hM : Smooth M) (hV : Smooth V)
    (hp : Function.Periodic M T) (hv : Function.Periodic V T)
    (da : ∀ t, HasDerivAt M (V t) t)
    (dv : ∀ t, HasDerivAt V (d-K*M t-2*M t^3) t)
    (G : GeneralCertificate M T τ) :
    ∀ N : ℕ, ∃ K C : ℝ, 1≤K ∧ 0≤C ∧ ∀ k>K,
      ‖FHTMResonance.selected G k-FHTMResonance.reference G k‖ ≤ C*(k⁻¹)^N := by
  have hf := FHTMS11.dust_family K d hM hV hp hv da dv
  have hn : 0 < nrm (FHTMS11.dustP M d) (FHTMS11.dustQ V) (FHTMS11.dustR M K) 0 0 := by
    have hd4 : -(d/4) ≠ 0 := by
      intro h
      apply hd
      linarith
    have hh : 0 < (-(d/4))^2 := by positivity
    simpa [nrm, FHTMS11.dustP, FHTMS11.dustQ, FHTMS11.dustR, Polynomial.eval_monomial] using hh
  obtain ⟨J,P,Q,R,h,hpos⟩ := positive_family 3 _ _ _ hf ⟨0,hn⟩
  obtain ⟨I⟩ := to_normalized G.selection.flow h hpos
  intro N
  obtain ⟨B,C,hB,hC,hdec⟩ := FHTN66PolynomialDecay.normalized_reference_rapid hM I τ hτ G.auxiliary N
  refine ⟨B,C,hB,hC,?_⟩
  intro k hk
  -- Use the normalized invariant itself, not the pre-normalization polynomial.
  have hi := FHTKClosure.algebraic_projector_certificate I.inv.P I.inv.Q I.inv.R M T
    I.inv.positive_norm I.inv.exact_bloch I.inv.periodic_P I.inv.periodic_Q I.inv.periodic_R k
  have hm := FHTKClosure.periodic_projector_commutes k M (G.selection.flow.U k)
    (FHTKClosure.algebraicProjector I.inv.P I.inv.Q I.inv.R k) T
    (G.selection.flow.ode k) (G.selection.flow.initial k)
    (G.selection.flow.unitary k) (G.selection.flow.unitary_right k) hi.2.2.2.2 hi.2.2.2.1
  have hnear := G.selection.nearest k _ (hi.1 0) (hi.2.1 0) (hi.2.2.1 0) hm
  rw [← G.reference_representation k] at hnear
  exact hnear.trans (hdec k hk)

theorem dust_geometric_all_tori {M V : ℝ → ℝ} {T τ : ℝ} (K d : ℝ)
    (hd : d ≠ 0) (hT : 0<T) (hτ : 0<τ) (hM : Smooth M) (hV : Smooth V)
    (hp : Function.Periodic M T) (hv : Function.Periodic V T)
    (da : ∀ t, HasDerivAt M (V t) t)
    (dv : ∀ t, HasDerivAt V (d-K*M t-2*M t^3) t) :
    ∃ G : GeneralCertificate M T τ, ∀ (θ : Shift) (hθ : ∀ j, |θ j|≤1) (l : ℝ) (hl : 0<l)
      (e : FHTN7.PSpace ≃L[ℝ] FHTN12A.E),
      FHTNTorusCriterion.SmoothPhysicalCoefficients G θ l ∧
      matrixWavefront e (FHTN11.chosen θ hθ l hl G)=torusGeometricRelation l e := by
  obtain ⟨G⟩ := general_analytic_completion M hM T τ hT hτ hp
  exact ⟨G, fun θ hθ l hl e => FHTMS15.uniform_geometric_torus G hM hT hp
    (dust_geometric_rapid K d hd hτ hM hV hp hv da dv G) θ hθ l hl e⟩
end FHTMS18
#print axioms FHTMS18.dust_geometric_rapid
#print axioms FHTMS18.dust_geometric_all_tori

namespace FHTMS19
open Filter
open scoped Topology

theorem local_meromorphic_crossing (C D K L v : ℂ) (hv : v ≠ 0) (hL : v^2 = -L) :
    ∃ b w : ℂ → ℂ, AnalyticAt ℂ b 0 ∧ AnalyticAt ℂ w 0 ∧ b 0 = 0 ∧
      deriv b 0 = v ∧ MeromorphicAt (fun z => 1 / b z) 0 ∧
      (∀ᶠ z in 𝓝 (0 : ℂ), HasDerivAt b (w z) z ∧
        HasDerivAt w (2*C*(b z)^3+3*D/2*(b z)^2-K*b z) z ∧
        (w z)^2=C*(b z)^4+D*(b z)^3-K*(b z)^2-L) := by
  obtain ⟨b,w,hb,hw,hb0,hw0,h⟩ := FHTMS16.reciprocal_crossing C D K L v hv hL
  have h0 := Filter.Eventually.self_of_nhds h
  exact ⟨b,w,hb,hw,hb0,h0.1.deriv.trans hw0,FHTMS14.reciprocal_meromorphic b 0 hb,h⟩
end FHTMS19
#print axioms FHTMS19.local_meromorphic_crossing

namespace FHTMS20
open Polynomial

-- Extract the spectral recursion from a polynomial identity, rather than
-- postulating a recursion on the individual spectral coefficients.
theorem spectral_coefficient (q v : ℂ) (B J H : Polynomial ℂ)
    (h : H - C (4*q)*J + C 4 * (X*J) - C (2*v)*B = 0) (n : ℕ) :
    4*J.coeff n = -H.coeff (n+1)+4*q*J.coeff (n+1)+2*v*B.coeff (n+1) := by
  have hh := congrArg (fun p : Polynomial ℂ => p.coeff (n+1)) h
  simp only [coeff_sub, coeff_add, coeff_C_mul, coeff_X_mul, coeff_zero] at hh
  linear_combination hh

theorem spectral_terminal (q v : ℂ) (B J H : Polynomial ℂ)
    (h : H - C (4*q)*J + C 4 * (X*J) - C (2*v)*B = 0) :
    H.coeff 0 = 4*q*J.coeff 0+2*v*B.coeff 0 := by
  have hh := congrArg (fun p : Polynomial ℂ => p.coeff 0) h
  simp at hh
  linear_combination hh

theorem spectral_top (q v : ℂ) (B J H : Polynomial ℂ) (g : ℕ)
    (h : H - C (4*q)*J + C 4 * (X*J) - C (2*v)*B = 0)
    (hb : B.coeff (g+1)=0) (hj : J.coeff (g+1)=0) (hh : H.coeff (g+1)=0) :
    J.coeff g = 0 := by
  have he := spectral_coefficient q v B J H h g
  rw [hb,hj,hh] at he
  linear_combination he / 4
end FHTMS20
#print axioms FHTMS20.spectral_coefficient
#print axioms FHTMS20.spectral_terminal
#print axioms FHTMS20.spectral_top

namespace FHTMS22

-- The scalar companion entries obtained by conjugating the Bloch invariant.
def upper (Q R : ℂ) : ℂ := -Q+Complex.I*R
def diagonal (k M P Q R : ℂ) : ℂ := k*P+Complex.I*M*upper Q R
def lower (k M P Q R : ℂ) : ℂ :=
  k^2*(-Q-Complex.I*R)-2*Complex.I*k*M*P+M^2*upper Q R
def potential (k M V : ℂ) : ℂ := -k^2-M^2-Complex.I*V

theorem upper_balance (k M P Q R : ℂ) :
    -(2*k*P-2*M*R)+Complex.I*(2*M*Q) = -2*diagonal k M P Q R := by
  unfold diagonal upper
  linear_combination 2*M*R*Complex.I_sq

theorem diagonal_balance (k M V P Q R : ℂ) :
    k*(-2*k*Q)+Complex.I*V*upper Q R+Complex.I*M*(-2*diagonal k M P Q R) =
      lower k M P Q R-potential k M V*upper Q R := by
  unfold diagonal lower potential upper
  linear_combination (-2*M^2*(-Q+Complex.I*R))*Complex.I_sq

theorem lower_balance (k M V P Q R : ℂ) :
    k^2*(-(2*k*P-2*M*R)-Complex.I*(2*M*Q))-
      2*Complex.I*k*(V*P+M*(-2*k*Q))+
      2*M*V*upper Q R+M^2*(-2*diagonal k M P Q R) =
      2*potential k M V*diagonal k M P Q R := by
  unfold diagonal potential upper
  linear_combination (2*k^2*M*R+2*M*V*(-Q+Complex.I*R))*Complex.I_sq

-- The conjugation is injective away from zero spectral momentum.
theorem companion_injective (k M P Q R : ℂ) (hk : k ≠ 0)
    (hb : upper Q R = 0) (ha : diagonal k M P Q R = 0)
    (hc : lower k M P Q R = 0) : P = 0 ∧ Q = 0 ∧ R = 0 := by
  unfold diagonal at ha
  rw [hb, mul_zero, add_zero] at ha
  have hp := (mul_eq_zero.mp ha).resolve_left hk
  unfold lower at hc
  rw [hp, hb] at hc
  have hl : k^2*(-Q-Complex.I*R) = 0 := by linear_combination hc
  have hminus := (mul_eq_zero.mp hl).resolve_left (pow_ne_zero 2 hk)
  unfold upper at hb
  have hq : Q = 0 := by linear_combination -hb/2-hminus/2
  have hi : Complex.I*R = 0 := by
    rw [hq, neg_zero, zero_add] at hb
    exact hb
  exact ⟨hp,hq,(mul_eq_zero.mp hi).resolve_left Complex.I_ne_zero⟩

set_option maxHeartbeats 2000000 in
theorem upper_derivative {M P Q R : ℂ → ℂ} (k t : ℂ)
    (hQ : HasDerivAt Q (2*k*P t-2*M t*R t) t)
    (hR : HasDerivAt R (2*M t*Q t) t) :
    HasDerivAt (fun z => upper (Q z) (R z))
      (-2*diagonal k (M t) (P t) (Q t) (R t)) t := by
  exact (hQ.neg.add (hR.const_mul Complex.I)).congr_deriv
    (upper_balance k (M t) (P t) (Q t) (R t))

set_option maxHeartbeats 2000000 in
theorem diagonal_derivative {M P Q R : ℂ → ℂ} (k t V : ℂ)
    (hM : HasDerivAt M V t) (hP : HasDerivAt P (-2*k*Q t) t)
    (hQ : HasDerivAt Q (2*k*P t-2*M t*R t) t)
    (hR : HasDerivAt R (2*M t*Q t) t) :
    HasDerivAt (fun z => diagonal k (M z) (P z) (Q z) (R z))
      (lower k (M t) (P t) (Q t) (R t)-potential k (M t) V*upper (Q t) (R t)) t := by
  have hb := upper_derivative k t hQ hR
  have hh := (hP.const_mul k).add ((hM.const_mul Complex.I).mul hb)
  exact hh.congr_deriv (by
    rw [← diagonal_balance]
    ring)

end FHTMS22
#print axioms FHTMS22.upper_balance
#print axioms FHTMS22.diagonal_balance
#print axioms FHTMS22.lower_balance
#print axioms FHTMS22.companion_injective
#print axioms FHTMS22.upper_derivative
#print axioms FHTMS22.diagonal_derivative

namespace FHTMS24

-- Coefficients indexed relative to the lower Laurent exponent.
-- The four-term convolution is sufficient at offsets zero through three.
def rhs (p : ℂ) (q b : ℕ → ℂ) (s : ℕ) : ℂ :=
  (p-s)*(p-s+1)*(p-s+2)*b s +
    ∑ i ∈ Finset.range (s+1),
      (4*((s-i : ℕ) : ℂ)-4*p+2*(i : ℂ)-4)*q i*b (s-i)

theorem rhs_zero (p : ℂ) (q b : ℕ → ℂ) :
    rhs p q b 0 = (p+1)*(p*(p+2)-4*q 0)*b 0 := by
  simp [rhs]
  ring

theorem rhs_one (p : ℂ) (q b : ℕ → ℂ) (hq : q 1 = 0) :
    rhs p q b 1 = p*((p-1)*(p+1)-4*q 0)*b 1 := by
  norm_num [rhs, Finset.sum_range_succ, hq]
  ring

theorem rhs_three (p : ℂ) (q b : ℕ → ℂ) (hq : q 1 = 0) (hb : b 1 = 0) :
    rhs p q b 3 = (p-2)*((p-3)*(p-1)-4*q 0)*b 3+(2-4*p)*q 3*b 0 := by
  norm_num [rhs, Finset.sum_range_succ, hq, hb]
  ring

-- The derivative on the next coefficient row has exponent -2(j+1)+s.
structure LaurentRows (q : ℕ → ℂ) where
  b : ℕ → ℕ → ℂ
  initial : b 0 0 = 1
  initialGap : b 0 1 = 0
  initialOdd : b 0 3 = 0
  recursion : ∀ j s : ℕ, 4*((s : ℂ)-2*((j : ℂ)+1))*b (j+1) s = rhs (2*(j : ℂ)) q (b j) s
  terminal : ∃ N : ℕ, 1 ≤ N ∧ b N 0 = 0 ∧ b N 3 = 0

theorem row_gap {q : ℕ → ℂ} (h : q 1 = 0) (S : LaurentRows q) : ∀ j, S.b j 1 = 0 := by
  intro j
  induction j with
  | zero => exact S.initialGap
  | succ j ih =>
    have hh := S.recursion j 1
    rw [rhs_one _ _ _ h, ih, mul_zero] at hh
    have hn : 4*((1 : ℂ)-2*((j : ℂ)+1)) ≠ 0 := by
      intro hz
      have hr := congrArg Complex.re hz
      simp [Complex.mul_re, Complex.sub_re, Complex.add_re] at hr
      have hj : 0 ≤ (j : ℝ) := by positivity
      linarith
    exact (mul_eq_zero.mp hh).resolve_left hn

theorem row_even {q : ℕ → ℂ} (S : LaurentRows q) (j : ℕ) :
    2*((j : ℂ)+1)*S.b (j+1) 0 = (2*(j : ℂ)+1)*(q 0-(j : ℂ)*((j : ℂ)+1))*S.b j 0 := by
  have h := S.recursion j 0
  rw [rhs_zero] at h
  push_cast at h
  linear_combination -h/4

theorem row_odd {q : ℕ → ℂ} (hq : q 1 = 0) (S : LaurentRows q) (j : ℕ) :
    4*(2*(j : ℂ)-1)*S.b (j+1) 3 =
      (2*(j : ℂ)-2)*(4*q 0-(2*(j : ℂ)-3)*(2*(j : ℂ)-1))*S.b j 3+
      (8*(j : ℂ)-2)*q 3*S.b j 0 := by
  have h := S.recursion j 3
  rw [rhs_three _ _ _ hq (row_gap hq S j)] at h
  push_cast at h
  linear_combination -h

theorem row_initial_odd {q : ℕ → ℂ} (hq : q 1 = 0) (S : LaurentRows q) :
    S.b 1 3 = q 3*S.b 0 0/2 := by
  have h := row_odd hq S 0
  rw [S.initialOdd] at h
  simp only [Nat.cast_zero, zero_add] at h
  linear_combination -h/4

theorem laurent_selection (r D : ℝ) (hr : 0 < r) (hD : D ≠ 0)
    (q : ℕ → ℂ) (hA : q 0 = ((r*(r+1) : ℝ) : ℂ)) (hg : q 1 = 0)
    (hv : q 3 = Complex.I*((-D*r*(r-1)/4 : ℝ) : ℂ)) (S : LaurentRows q) : r = 1 := by
  obtain ⟨N,hN,hc,hd⟩ := S.terminal
  refine FHTMS10.complex_dust_selection r D hr hD (fun j => S.b j 0) (fun j => S.b j 3)
    N hN S.initial ?_ hc hd ?_ ?_
  · rw [← hv]
    exact row_initial_odd hg S
  · intro j
    rw [← hA]
    exact row_even S j
  · intro j _
    rw [← hA, ← hv]
    exact row_odd hg S j

end FHTMS24
#print axioms FHTMS24.rhs_zero
#print axioms FHTMS24.rhs_one
#print axioms FHTMS24.rhs_three
#print axioms FHTMS24.row_gap
#print axioms FHTMS24.row_even
#print axioms FHTMS24.row_odd
#print axioms FHTMS24.row_initial_odd
#print axioms FHTMS24.laurent_selection

namespace FHTMS26
open FHTMS22

set_option maxHeartbeats 2000000 in
theorem lower_derivative {M P Q R : ℂ → ℂ} (k t V : ℂ)
    (hM : HasDerivAt M V t) (hP : HasDerivAt P (-2*k*Q t) t)
    (hQ : HasDerivAt Q (2*k*P t-2*M t*R t) t)
    (hR : HasDerivAt R (2*M t*Q t) t) :
    HasDerivAt (fun z => lower k (M z) (P z) (Q z) (R z))
      (2*potential k (M t) V*diagonal k (M t) (P t) (Q t) (R t)) t := by
  have hb := upper_derivative k t hQ hR
  have hh := (((hQ.neg.sub (hR.const_mul Complex.I)).const_mul (k^2)).sub
    ((hM.mul hP).const_mul (2*Complex.I*k))).add ((hM.pow 2).mul hb)
  have hf : (fun z => lower k (M z) (P z) (Q z) (R z)) =
      (fun z => k^2*(-Q z-Complex.I*R z)-2*Complex.I*k*(M z*P z)+
        (M z)^2*upper (Q z) (R z)) := by
    funext z
    unfold lower
    ring
  rw [hf]
  exact hh.congr_deriv (by
    rw [← lower_balance]
    norm_num; ring)

set_option maxHeartbeats 2000000 in
theorem scalar_nontrivial {M P Q R V : ℂ → ℂ} (k : ℂ) (hk : k ≠ 0)
    (hM : ∀ t, HasDerivAt M (V t) t)
    (hP : ∀ t, HasDerivAt P (-2*k*Q t) t)
    (hQ : ∀ t, HasDerivAt Q (2*k*P t-2*M t*R t) t)
    (hR : ∀ t, HasDerivAt R (2*M t*Q t) t)
    (hb : (fun z => upper (Q z) (R z)) = 0) :
    ∀ t, P t = 0 ∧ Q t = 0 ∧ R t = 0 := by
  have hh := FHTMS10.companion_nontrivial
    (a := fun z => diagonal k (M z) (P z) (Q z) (R z))
    (c := fun z => lower k (M z) (P z) (Q z) (R z))
    (q := fun z => potential k (M z) (V z)) hb
    (fun t => upper_derivative k t (hQ t) (hR t))
    (fun t => diagonal_derivative k t (V t) (hM t) (hP t) (hQ t) (hR t))
  intro t
  exact companion_injective k (M t) (P t) (Q t) (R t) hk
    (congrFun hb t) (congrFun hh.1 t) (congrFun hh.2 t)

set_option maxHeartbeats 20000000 in
theorem scalar_third_derivative {M P Q R V : ℂ → ℂ} (k t W : ℂ)
    (hM : HasDerivAt M (V t) t) (hV : HasDerivAt V W t)
    (hP : HasDerivAt P (-2*k*Q t) t)
    (hQ : HasDerivAt Q (2*k*P t-2*M t*R t) t)
    (hR : HasDerivAt R (2*M t*Q t) t) :
    HasDerivAt (fun z => 2*potential k (M z) (V z)*upper (Q z) (R z)-
      2*lower k (M z) (P z) (Q z) (R z))
      (4*potential k (M t) (V t)*(-2*diagonal k (M t) (P t) (Q t) (R t))+
       2*(-2*M t*V t-Complex.I*W)*upper (Q t) (R t)) t := by
  have hq : HasDerivAt (fun z => potential k (M z) (V z))
      (-2*M t*V t-Complex.I*W) t := by
    unfold potential
    exact (((hM.pow 2).const_sub (-k^2)).sub (hV.const_mul Complex.I)).congr_deriv (by norm_num)
  exact FHTMS10.companion_third
    (a := fun z => diagonal k (M z) (P z) (Q z) (R z))
    (b := fun z => upper (Q z) (R z))
    (c := fun z => lower k (M z) (P z) (Q z) (R z))
    (q := fun z => potential k (M z) (V z))
    (Q := fun _ => -2*M t*V t-Complex.I*W)
    t (upper_derivative k t hQ hR)
    (lower_derivative k t (V t) hM hP hQ hR) hq

end FHTMS26
#print axioms FHTMS26.lower_derivative
#print axioms FHTMS26.scalar_nontrivial
#print axioms FHTMS26.scalar_third_derivative

namespace FHTMS27
open Polynomial

-- Finite Taylor truncations retain each coefficient below the cutoff.
noncomputable def trunc (a : ℕ → ℂ) (N : ℕ) : Polynomial ℂ :=
  ∑ i ∈ Finset.range N, monomial i (a i)

theorem trunc_coeff (a : ℕ → ℂ) (N s : ℕ) :
    (trunc a N).coeff s = if s < N then a s else 0 := by
  induction N with
  | zero => simp [trunc]
  | succ N ih =>
    rw [trunc, Finset.sum_range_succ, coeff_add]
    change (trunc a N).coeff s + (monomial N (a N)).coeff s = _
    rw [ih, coeff_monomial]
    by_cases h : s < N
    · have hne : N ≠ s := by omega
      have hs : s < N+1 := by omega
      simp_all
    · by_cases he : s = N
      · subst s
        simp
      · have hs : ¬ s < N+1 := by omega
        have hn : N ≠ s := Ne.symm he
        simp [h, hs, hn]

-- A polynomial identity at every finite cutoff implies the coefficient law.
theorem coefficient_from_truncations (a b : ℕ → ℂ)
    (h : ∀ N, trunc a N = trunc b N) : a = b := by
  funext s
  have hh := congrArg (fun p : Polynomial ℂ => p.coeff s) (h (s+1))
  simpa only [trunc_coeff, Nat.lt_succ_self, ite_true] using hh

theorem rows_from_truncations (q : ℕ → ℂ) (b : ℕ → ℕ → ℂ)
    (h0 : b 0 0 = 1) (h1 : b 0 1 = 0) (h3 : b 0 3 = 0)
    (ht : ∃ N : ℕ, 1 ≤ N ∧ b N 0 = 0 ∧ b N 3 = 0)
    (h : ∀ j N : ℕ,
      trunc (fun s => 4*((s : ℂ)-2*((j : ℂ)+1))*b (j+1) s) N =
      trunc (FHTMS24.rhs (2*(j : ℂ)) q (b j)) N) :
    Nonempty (FHTMS24.LaurentRows q) := by
  refine ⟨⟨b,h0,h1,h3,?_,ht⟩⟩
  intro j s
  exact congrFun (coefficient_from_truncations _ _ (h j)) s

end FHTMS27
#print axioms FHTMS27.trunc_coeff
#print axioms FHTMS27.coefficient_from_truncations
#print axioms FHTMS27.rows_from_truncations

namespace FHTMS28
open Polynomial

-- The complex spectral first integral eliminates the need to integrate
-- the stationary recursion separately at every degree.
theorem complex_spectral_integral {q b c d : ℂ → ℂ} (t : ℂ)
    (hq : HasDerivAt q (deriv q t) t)
    (hb : HasDerivAt b (c t) t)
    (hc : HasDerivAt c (d t) t)
    (hd : HasDerivAt d (4*q t*c t+2*deriv q t*b t) t) :
    HasDerivAt (fun s => c s^2-2*b s*d s+4*q s*b s^2) 0 t := by
  apply (((hc.pow 2).sub ((hb.const_mul 2).mul hd)).add
    ((hq.const_mul 4).mul (hb.pow 2))).congr_deriv
  norm_num; ring

-- The normalized reversed spectral polynomial has constant term one.
-- The two endpoint contributions to its square are therefore linear
-- in the next coefficient, while the interior uses only lower degrees.
theorem square_next (B : Polynomial ℂ) (hB : B.coeff 0 = 1) (n : ℕ) :
    (B*B).coeff (n+1) = 2*B.coeff (n+1) +
      ∑ i ∈ Finset.range n, B.coeff (i+1)*B.coeff (n-i) := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ]
  rw [Finset.sum_range_succ']
  simp only [Nat.sub_self, Nat.sub_zero, hB, one_mul, mul_one]
  have he : (∑ i ∈ Finset.range n, B.coeff (i+1)*B.coeff (n+1-(i+1))) =
      ∑ i ∈ Finset.range n, B.coeff (i+1)*B.coeff (n-i) := by
    apply Finset.sum_congr rfl
    intro i hi
    congr 2
    omega
  rw [he]
  ring

-- Reversal of the conserved polynomial identity in the energy variable.
-- C is the reversed spectral constant; J and H are the first and second
-- time derivatives of the normalized reversed polynomial B.
theorem next_from_integral (q : ℂ) (B J H S : Polynomial ℂ)
    (hB : B.coeff 0 = 1)
    (h : C 4*(B*B) + X*(C 2*(B*H)-J*J-C (4*q)*(B*B)) = S)
    (n : ℕ) :
    8*B.coeff (n+1) = S.coeff (n+1) -
      4*(∑ i ∈ Finset.range n, B.coeff (i+1)*B.coeff (n-i)) -
      2*(B*H).coeff n + (J*J).coeff n + 4*q*(B*B).coeff n := by
  have hh := congrArg (fun p : Polynomial ℂ => p.coeff (n+1)) h
  simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_mul] at hh
  rw [square_next B hB n] at hh
  linear_combination hh

-- All products on the right of the preceding identity depend only on
-- coefficients at indices at most n, not on the unknown next coefficient.
theorem product_prefix (B J B₁ J₁ : Polynomial ℂ) (n : ℕ)
    (hb : ∀ i ≤ n, B.coeff i = B₁.coeff i)
    (hj : ∀ i ≤ n, J.coeff i = J₁.coeff i) :
    (B*J).coeff n = (B₁*J₁).coeff n := by
  rw [Polynomial.coeff_mul, Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  rw [hb i (by omega), hj (n-i) (by omega)]

end FHTMS28
#print axioms FHTMS28.complex_spectral_integral
#print axioms FHTMS28.square_next
#print axioms FHTMS28.next_from_integral
#print axioms FHTMS28.product_prefix

namespace FHTMS29
open Polynomial

-- Meromorphic closure of a finite coefficient convolution.
theorem meromorphic_sum (f : ℕ → ℂ → ℂ) (z : ℂ) (N : ℕ)
    (h : ∀ i < N, MeromorphicAt (f i) z) :
    MeromorphicAt (fun t => ∑ i ∈ Finset.range N, f i t) z := by
  induction N with
  | zero =>
    simpa only [Finset.range_zero, Finset.sum_empty] using
      (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => (0 : ℂ)) z).meromorphicAt
  | succ N ih =>
    have hprev := ih (fun i hi => h i (by omega))
    have hn := h N (Nat.lt_succ_self N)
    have he : (fun t => ∑ i ∈ Finset.range (N+1), f i t) =
        (fun t => (∑ i ∈ Finset.range N, f i t) + f N t) := by
      funext t
      exact Finset.sum_range_succ (fun i => f i t) N
    rw [he]
    exact hprev.add hn

theorem meromorphic_product_coeff (B J : ℂ → Polynomial ℂ) (z : ℂ) (n : ℕ)
    (hb : ∀ i ≤ n, MeromorphicAt (fun t => (B t).coeff i) z)
    (hj : ∀ i ≤ n, MeromorphicAt (fun t => (J t).coeff i) z) :
    MeromorphicAt (fun t => (B t * J t).coeff n) z := by
  simp only [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply meromorphic_sum
  intro i hi
  exact (hb i (by omega)).mul (hj (n-i) (by omega))

-- The reversed conserved identity determines every coefficient locally.
-- J and H are the actual coefficient derivatives, not independent data.
set_option maxHeartbeats 4000000 in
theorem meromorphic_coefficients (q : ℂ → ℂ) (B J H : ℂ → Polynomial ℂ)
    (S : Polynomial ℂ) (z : ℂ)
    (hq : MeromorphicAt q z)
    (hB : ∀ t, (B t).coeff 0 = 1)
    (hJ : ∀ i t, (J t).coeff i = deriv (fun s => (B s).coeff i) t)
    (hH : ∀ i t, (H t).coeff i = deriv (fun s => (J s).coeff i) t)
    (h : ∀ t, C 4*(B t*B t) + X*(C 2*(B t*H t)-J t*J t-C (4*q t)*(B t*B t)) = S) :
    ∀ n, MeromorphicAt (fun t => (B t).coeff n) z := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simpa only [hB] using (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => (1 : ℂ)) z).meromorphicAt
    | succ n =>
      have hb : ∀ i ≤ n, MeromorphicAt (fun t => (B t).coeff i) z :=
        fun i hi => ih i (by omega)
      have hj : ∀ i ≤ n, MeromorphicAt (fun t => (J t).coeff i) z := by
        intro i hi
        simpa only [hJ] using (hb i hi).deriv
      have hh : ∀ i ≤ n, MeromorphicAt (fun t => (H t).coeff i) z := by
        intro i hi
        simpa only [hH] using (hj i hi).deriv
      have hs : MeromorphicAt (fun t => ∑ i ∈ Finset.range n,
          (B t).coeff (i+1)*(B t).coeff (n-i)) z := by
        apply meromorphic_sum
        intro i hi
        exact (hb (i+1) (by omega)).mul (hb (n-i) (by omega))
      have hbh := meromorphic_product_coeff B H z n hb hh
      have hjj := meromorphic_product_coeff J J z n hj hj
      have hbb := meromorphic_product_coeff B B z n hb hb
      have hc (c : ℂ) : MeromorphicAt (fun _ : ℂ => c) z := analyticAt_const.meromorphicAt
      have hm := (((((hc (S.coeff (n+1))).sub ((hc 4).mul hs)).sub
        ((hc 2).mul hbh)).add hjj).add (((hc 4).mul hq).mul hbb)).div (hc 8)
      have he : (fun t => (B t).coeff (n+1)) = (fun t =>
          (S.coeff (n+1)-4*(∑ i ∈ Finset.range n, (B t).coeff (i+1)*(B t).coeff (n-i))-
          2*(B t*H t).coeff n+(J t*J t).coeff n+4*q t*(B t*B t).coeff n)/8) := by
        funext t
        have ht := FHTMS28.next_from_integral (q t) (B t) (J t) (H t) S (hB t) (h t) n
        apply (eq_div_iff (by norm_num : (8 : ℂ) ≠ 0)).2
        linear_combination ht
      rw [he]
      exact hm

end FHTMS29
#print axioms FHTMS29.meromorphic_sum
#print axioms FHTMS29.meromorphic_product_coeff
#print axioms FHTMS29.meromorphic_coefficients

namespace FHTMS30

-- Local coefficients of q = -r^2*u^2 + I*r*u' at a pole of residue I.
theorem miura_pole (r : ℂ) :
    -r^2*Complex.I^2-Complex.I*r*Complex.I = r*(r+1) := by
  linear_combination (-r^2-r)*Complex.I_sq

theorem miura_linear (r δ : ℂ) :
    -r^2*(2*Complex.I*(-δ/8))+Complex.I*r*(2*(-δ/8)) =
      Complex.I*δ*r*(r-1)/4 := by
  ring

-- Conditional on the local odd-coefficient rigidity of the potential.
theorem selection_from_odd (r δ : ℝ) (hr : 0 < r) (hd : δ ≠ 0)
    (h : Complex.I*((δ*r*(r-1)/4 : ℝ) : ℂ) = 0) : r = 1 := by
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have hz := (mul_eq_zero.mp h).resolve_left hI
  have hzR := congrArg Complex.re hz
  simp only [Complex.ofReal_re, Complex.zero_re] at hzR
  have hp : δ*r*(r-1) = 0 := by linarith
  have hδr : δ*r ≠ 0 := mul_ne_zero hd (ne_of_gt hr)
  have hh := (mul_eq_zero.mp hp).resolve_left hδr
  linarith

-- Connect the positive-sign Miura convention to the existing row theorem.
theorem selection_from_rows (r δ : ℝ) (hr : 0 < r) (hd : δ ≠ 0)
    (q : ℕ → ℂ) (hA : q 0 = ((r*(r+1) : ℝ) : ℂ)) (hg : q 1 = 0)
    (hv : q 3 = Complex.I*((δ*r*(r-1)/4 : ℝ) : ℂ))
    (S : FHTMS24.LaurentRows q) : r = 1 := by
  apply FHTMS24.laurent_selection r (-δ) hr (neg_ne_zero.mpr hd) q hA hg _ S
  rw [hv]
  ring

end FHTMS30
#print axioms FHTMS30.miura_pole
#print axioms FHTMS30.miura_linear
#print axioms FHTMS30.selection_from_odd
#print axioms FHTMS30.selection_from_rows

namespace FHTMS31
open Filter Topology FHTMS16
set_option maxHeartbeats 2000000

theorem regular_chart (C D K L x0 v0 : ℂ) (hv0 : v0≠0) (hC : v0^2=C*x0^4+D*x0^3-K*x0^2-L) :
    ∃ A V : ℂ → ℂ, AnalyticAt ℂ A 0 ∧ AnalyticAt ℂ V 0 ∧ A 0=x0 ∧ V 0=v0 ∧
      (∀ᶠ z in 𝓝 (0:ℂ), HasDerivAt A (V z) z ∧
        HasDerivAt V (2*C*(A z)^3+3*D/2*(A z)^2-K*A z) z ∧ (V z)^2=C*(A z)^4+D*(A z)^3-K*(A z)^2-L) := by
  let g := fun w : ℂ => C*w^4+D*w^3-K*w^2-L
  have hg : AnalyticAt ℂ g x0 := (((analyticAt_const.mul (analyticAt_id.pow 4)).add (analyticAt_const.mul (analyticAt_id.pow 3))).sub (analyticAt_const.mul (analyticAt_id.pow 2))).sub analyticAt_const
  have hval : v0^2=g x0 := hC
  obtain ⟨R,hR,hR0,hRs⟩ := complex_local_square_root g x0 v0 hg hv0 hval
  have hRn : R x0≠0 := by rw [hR0]; exact hv0
  have hRi : AnalyticAt ℂ (fun w => (R w)⁻¹) x0 := hR.inv hRn
  obtain ⟨F,hFa,hF0,hF'⟩ := complex_local_primitive (fun w => (R w)⁻¹) x0 hRi
  have hF00 := Filter.Eventually.self_of_nhds hF'
  have hd : deriv F x0≠0 := by rw [hF00.deriv]; exact inv_ne_zero hRn
  obtain ⟨A,hA,hA0,_,hAr⟩ := complex_local_inverse F x0 hFa hd
  rw [hF0] at hA hA0 hAr
  let V := fun z => R (A z)
  have hRa : AnalyticAt ℂ R (A 0) := by rwa [hA0]
  have hVa : AnalyticAt ℂ V 0 := hRa.comp hA
  have hA' := (Complex.analyticAt_iff_eventually_differentiableAt).1 hA
  have hAt : Tendsto A (𝓝 (0:ℂ)) (𝓝 x0) := by simpa [hA0] using hA.continuousAt.tendsto
  have hFn : ∀ᶠ z in 𝓝 (0:ℂ), HasDerivAt F (V z)⁻¹ (A z) := hAt.eventually hF'
  have hV0 : V 0=v0 := by simp [V,hA0,hR0]
  have hVn : ∀ᶠ z in 𝓝 (0:ℂ), V z≠0 := hVa.continuousAt.eventually_ne (by rw [hV0]; exact hv0)
  have hAe : (fun z => F (A z)) =ᶠ[𝓝 (0:ℂ)] id := hAr
  have hAder : ∀ᶠ z in 𝓝 (0:ℂ), HasDerivAt A (V z) z := by
    filter_upwards [hA',hFn,hVn,complex_eventually_local_eq (fun z => F (A z)) id 0 hAe] with z hz hf hn he
    have ha := hz.hasDerivAt
    have hcomp := hf.comp z ha
    have hi := hcomp.congr_of_eventuallyEq he.symm
    have heq := hi.unique (hasDerivAt_id z)
    apply ha.congr_deriv
    calc
      deriv A z=V z*((V z)⁻¹*deriv A z) := by rw [← mul_assoc,mul_inv_cancel₀ hn,one_mul]
      _=V z := by rw [heq,mul_one]
  have hRder : ∀ᶠ w in 𝓝 x0, HasDerivAt R ((4*C*w^3+3*D*w^2-2*K*w)/(2*R w)) w := by
    refine FHTMS16.complex_square_root_jet R g (fun w => 4*C*w^3+3*D*w^2-2*K*w) x0 hR hRn hRs ?_
    filter_upwards [] with w
    have h := (((((hasDerivAt_id w).pow 4).const_mul C).add (((hasDerivAt_id w).pow 3).const_mul D)).sub (((hasDerivAt_id w).pow 2).const_mul K)).sub_const L
    exact h.congr_deriv (by norm_num; ring)
  have hRe : ∀ᶠ z in 𝓝 (0:ℂ), HasDerivAt R ((4*C*(A z)^3+3*D*(A z)^2-2*K*A z)/(2*V z)) (A z) := by
    simpa only [V] using hAt.eventually hRder
  have hFried : ∀ᶠ z in 𝓝 (0:ℂ), (V z)^2=C*(A z)^4+D*(A z)^3-K*(A z)^2-L := hAt.eventually hRs
  refine ⟨A,V,hA,hVa,hA0,hV0,?_⟩
  filter_upwards [hAder,hRe,hVn,hFried] with z ha hv hn hf
  refine ⟨ha,?_,hf⟩
  apply (hv.comp z ha).congr_deriv
  field_simp [hn]
  ring

end FHTMS31
#print axioms FHTMS31.regular_chart

namespace FHTMS32
open Filter Topology

-- Recover the physical background on every regular point of the reciprocal chart.
theorem physical_energy (b w C D K L : ℂ) (hb : b ≠ 0)
    (h : w^2=C*b^4+D*b^3-K*b^2-L) :
    (-w/b^2)^2=C+D*(1/b)-K*(1/b)^2-L*(1/b)^4 := by
  field_simp [hb]
  linear_combination h

theorem physical_acceleration (b w C D K L : ℂ) (hb : b ≠ 0)
    (h : w^2=C*b^4+D*b^3-K*b^2-L) :
    2*w^2/b^3-(2*C*b^3+3*D/2*b^2-K*b)/b^2 =
      D/2-K*(1/b)-2*L*(1/b)^3 := by
  field_simp [hb]
  linear_combination 4*h

theorem physical_velocity {b w : ℂ → ℂ} {z : ℂ}
    (hb : HasDerivAt b (w z) z) (hn : b z ≠ 0) :
    HasDerivAt (fun t => 1/b t) (-w z/(b z)^2) z := by
  apply ((hasDerivAt_const z (1 : ℂ)).div hb hn).congr_deriv
  ring

theorem physical_velocity_derivative {b w : ℂ → ℂ} {z : ℂ} (C D K L : ℂ)
    (hb : HasDerivAt b (w z) z) (hn : b z ≠ 0)
    (hw : HasDerivAt w (2*C*(b z)^3+3*D/2*(b z)^2-K*b z) z)
    (he : (w z)^2=C*(b z)^4+D*(b z)^3-K*(b z)^2-L) :
    HasDerivAt (fun t => -w t/(b t)^2)
      (D/2-K*(1/b z)-2*L*(1/b z)^3) z := by
  have hb2 : HasDerivAt (fun t => (b t)^2) (2*b z*w z) z :=
    (hb.pow 2).congr_deriv (by ring)
  refine (hw.neg.div hb2 (pow_ne_zero 2 hn)).congr_deriv ?_
  change ((-(2*C*(b z)^3+3*D/2*(b z)^2-K*b z))*(b z)^2 -
    (-w z)*(2*b z*w z))/((b z)^2)^2 = _
  calc
    _ = 2*(w z)^2/(b z)^3-(2*C*(b z)^3+3*D/2*(b z)^2-K*b z)/(b z)^2 := by
      field_simp [hn]
      ring
    _ = _ := physical_acceleration (b z) (w z) C D K L hn he

-- A reciprocal chart produces an actual physical solution wherever regular.
theorem chart_physical {b w : ℂ → ℂ} (C D K L : ℂ)
    (h : ∀ᶠ z in 𝓝 (0:ℂ), HasDerivAt b (w z) z ∧
      HasDerivAt w (2*C*(b z)^3+3*D/2*(b z)^2-K*b z) z ∧
      (w z)^2=C*(b z)^4+D*(b z)^3-K*(b z)^2-L) :
    ∀ᶠ z in 𝓝 (0:ℂ), b z ≠ 0 →
      HasDerivAt (fun t => 1/b t) (-w z/(b z)^2) z ∧
      HasDerivAt (fun t => -w t/(b t)^2) (D/2-K*(1/b z)-2*L*(1/b z)^3) z ∧
      (-w z/(b z)^2)^2=C+D*(1/b z)-K*(1/b z)^2-L*(1/b z)^4 := by
  filter_upwards [h] with z hz hn
  exact ⟨physical_velocity hz.1 hn, physical_velocity_derivative C D K L hz.1 hn hz.2.1 hz.2.2,
    physical_energy (b z) (w z) C D K L hn hz.2.2⟩

end FHTMS32
#print axioms FHTMS32.physical_energy
#print axioms FHTMS32.physical_acceleration
#print axioms FHTMS32.physical_velocity
#print axioms FHTMS32.physical_velocity_derivative
#print axioms FHTMS32.chart_physical

namespace FHTMS33
open Filter Topology

-- Meromorphic potential of the actual reciprocal chart, including its derivative.
theorem chart_potential (b : ℂ → ℂ) (z m : ℂ) (hb : AnalyticAt ℂ b z) :
    MeromorphicAt (fun t => -m^2*(1/b t)^2+Complex.I*m*deriv (fun s => 1/b s) t) z := by
  have ha := FHTMS14.reciprocal_meromorphic b z hb
  have hc (c : ℂ) : MeromorphicAt (fun _ : ℂ => c) z := analyticAt_const.meromorphicAt
  have he : (fun t => -m^2*(1/b t)^2+Complex.I*m*deriv (fun s => 1/b s) t) =
      (fun t => (-m^2)*((1/b t)*(1/b t))+(Complex.I*m)*deriv (fun s => 1/b s) t) := by
    funext t
    ring
  rw [he]
  exact ((hc (-m^2)).mul (ha.mul ha)).add ((hc (Complex.I*m)).mul ha.deriv)

end FHTMS33
#print axioms FHTMS33.chart_potential

namespace FHTMS34

-- Reduction of differential polynomials on the background curve.
def energy (C D K L x : ℂ) : ℂ := C+D*x-K*x^2-L*x^4

noncomputable def force (D K L x : ℂ) : ℂ := D/2-K*x-2*L*x^3

theorem energy_derivative (C D K L x : ℂ) :
    HasDerivAt (energy C D K L) (2*force D K L x) x := by
  unfold energy force
  have h := (((hasDerivAt_const x C).add ((hasDerivAt_id x).const_mul D)).sub
    (((hasDerivAt_id x).pow 2).const_mul K)).sub (((hasDerivAt_id x).pow 4).const_mul L)
  exact h.congr_deriv (by norm_num; ring)

theorem pair_product (F v A B P Q : ℂ) (h : v^2=F) :
    (A+v*B)*(P+v*Q) = (A*P+F*B*Q)+v*(A*Q+B*P) := by
  linear_combination B*Q*h

theorem pair_square (F v A B : ℂ) (h : v^2=F) :
    (A+v*B)^2=A^2+F*B^2+v*(2*A*B) := by
  linear_combination B^2*h

theorem pair_separation (v A B : ℂ) (hv : v≠0)
    (hp : A+v*B=0) (hm : A-v*B=0) : A=0 ∧ B=0 := by
  have ha : A=0 := by linear_combination (1/2 : ℂ)*hp + (1/2 : ℂ)*hm
  have hb : v*B=0 := by linear_combination (1/2 : ℂ)*hp - (1/2 : ℂ)*hm
  exact ⟨ha,(mul_eq_zero.mp hb).resolve_left hv⟩

theorem pair_derivative {a v A B : ℂ → ℂ} {t : ℂ} (F G da db : ℂ)
    (ha : HasDerivAt a (v t) t) (hv : HasDerivAt v G t)
    (hA : HasDerivAt A da (a t)) (hB : HasDerivAt B db (a t))
    (he : (v t)^2=F) :
    HasDerivAt (fun s => A (a s)+v s*B (a s))
      (G*B (a t)+F*db+v t*da) t := by
  apply ((hA.comp t ha).add (hv.mul (hB.comp t ha))).congr_deriv
  calc
    _ = G*B (a t)+(v t)^2*db+v t*da := by
      simp only [Function.comp_apply]
      ring
    _ = _ := by rw [he]

end FHTMS34
#print axioms FHTMS34.energy_derivative
#print axioms FHTMS34.pair_product
#print axioms FHTMS34.pair_square
#print axioms FHTMS34.pair_separation
#print axioms FHTMS34.pair_derivative

namespace FHTMS35
open FHTMS34

-- The scalar potential and its first two derivatives in reduced form.
theorem potential_derivative {a v : ℂ → ℂ} {t : ℂ} (m G : ℂ)
    (ha : HasDerivAt a (v t) t) (hv : HasDerivAt v G t) :
    HasDerivAt (fun s => -m^2*(a s)^2+Complex.I*m*v s)
      (-2*m^2*a t*v t+Complex.I*m*G) t := by
  apply (((ha.pow 2).const_mul (-m^2)).add (hv.const_mul (Complex.I*m))).congr_deriv
  ring

theorem force_derivative {a v : ℂ → ℂ} {t : ℂ} (D K L : ℂ)
    (ha : HasDerivAt a (v t) t) :
    HasDerivAt (fun s => force D K L (a s)) ((-K-6*L*(a t)^2)*v t) t := by
  unfold force
  apply (((hasDerivAt_const t (D/2)).sub (ha.const_mul K)).sub ((ha.pow 3).const_mul (2*L))).congr_deriv
  ring

theorem potential_second {a v : ℂ → ℂ} {t : ℂ} (C D K L m : ℂ)
    (ha : HasDerivAt a (v t) t) (hv : HasDerivAt v (force D K L (a t)) t)
    (he : (v t)^2=energy C D K L (a t)) :
    HasDerivAt (fun s => -2*m^2*a s*v s+Complex.I*m*force D K L (a s))
      (-2*m^2*(energy C D K L (a t)+a t*force D K L (a t))+
        Complex.I*m*(-K-6*L*(a t)^2)*v t) t := by
  apply (((ha.const_mul (-2*m^2)).mul hv).add
    ((force_derivative D K L ha).const_mul (Complex.I*m))).congr_deriv
  linear_combination (-2*m^2)*he

end FHTMS35
#print axioms FHTMS35.potential_derivative
#print axioms FHTMS35.force_derivative
#print axioms FHTMS35.potential_second

namespace FHTMS36
open Filter Topology

-- Direct construction of the physical meromorphic chart at a reciprocal zero.
theorem physical_pole_chart (C D K L w0 : ℂ) (hw : w0≠0) (hL : w0^2= -L) :
    ∃ b w : ℂ → ℂ, AnalyticAt ℂ b 0 ∧ AnalyticAt ℂ w 0 ∧ b 0=0 ∧ w 0=w0 ∧
      MeromorphicAt (fun t => 1/b t) 0 ∧
      (∀ᶠ z in 𝓝 (0:ℂ), b z≠0 →
        HasDerivAt (fun t => 1/b t) (-w z/(b z)^2) z ∧
        HasDerivAt (fun t => -w t/(b t)^2) (D/2-K*(1/b z)-2*L*(1/b z)^3) z ∧
        (-w z/(b z)^2)^2=C+D*(1/b z)-K*(1/b z)^2-L*(1/b z)^4) := by
  obtain ⟨b,w,hb,ha,hb0,hw0,h⟩ := FHTMS16.reciprocal_crossing C D K L w0 hw hL
  exact ⟨b,w,hb,ha,hb0,hw0,FHTMS14.reciprocal_meromorphic b 0 hb,FHTMS32.chart_physical C D K L h⟩

end FHTMS36
#print axioms FHTMS36.physical_pole_chart

namespace FHTMS37
open Polynomial (X C)

abbrev Pair := Polynomial ℂ × Polynomial ℂ

noncomputable def W (c d k l : ℂ) : Polynomial ℂ := C c + C d * X - C k * X^2 - C l * X^4
noncomputable def G (d k l : ℂ) : Polynomial ℂ := C (d/2) - C k * X - C (2*l)*X^3
noncomputable def ev (x v : ℂ) (p : Pair) : ℂ := p.1.eval x + v*p.2.eval x
noncomputable def mul (w : Polynomial ℂ) (p q : Pair) : Pair :=
  (p.1*q.1+w*(p.2*q.2),p.1*q.2+p.2*q.1)
noncomputable def diff (w g : Polynomial ℂ) (p : Pair) : Pair :=
  (w*p.2.derivative+g*p.2,p.1.derivative)
noncomputable def sc (c : ℂ) (p : Pair) : Pair := (C c*p.1,C c*p.2)
noncomputable def potential (m : ℂ) : Pair := (C (-m^2)*X^2,C (Complex.I*m))

theorem W_eval (c d k l x : ℂ) : (W c d k l).eval x = FHTMS34.energy c d k l x := by
  simp only [W,FHTMS34.energy,Polynomial.eval_add,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_pow]

theorem G_eval (d k l x : ℂ) : (G d k l).eval x = FHTMS34.force d k l x := by
  simp only [G,FHTMS34.force,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_pow]

theorem ev_add (x v : ℂ) (p q : Pair) : ev x v (p+q)=ev x v p+ev x v q := by
  simp only [ev,Prod.fst_add,Prod.snd_add,Polynomial.eval_add]
  ring

theorem ev_sub (x v : ℂ) (p q : Pair) : ev x v (p-q)=ev x v p-ev x v q := by
  simp only [ev,Prod.fst_sub,Prod.snd_sub,Polynomial.eval_sub]
  ring

theorem ev_sc (x v c : ℂ) (p : Pair) : ev x v (sc c p)=c*ev x v p := by
  simp only [ev,sc,Polynomial.eval_mul,Polynomial.eval_C]
  ring

theorem ev_const (x v c : ℂ) : ev x v (C c,0)=c := by
  simp [ev]

theorem ev_zero (x v : ℂ) : ev x v 0=0 := by
  simp [ev]

set_option maxHeartbeats 2000000 in
theorem ev_mul (x v : ℂ) (w : Polynomial ℂ) (p q : Pair) (h : v^2=w.eval x) :
    ev x v (mul w p q)=ev x v p*ev x v q := by
  simp only [ev,mul,Polynomial.eval_add,Polynomial.eval_mul]
  have hp := FHTMS34.pair_product (w.eval x) v (p.1.eval x) (p.2.eval x)
    (q.1.eval x) (q.2.eval x) h
  calc
    _ = (p.1.eval x*q.1.eval x+w.eval x*p.2.eval x*q.2.eval x)+
        v*(p.1.eval x*q.2.eval x+p.2.eval x*q.1.eval x) := by ring
    _ = _ := hp.symm

theorem ev_potential (x v m : ℂ) : ev x v (potential m) = -m^2*x^2+Complex.I*m*v := by
  simp only [ev,potential,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X]
  ring

theorem ev_diff {a v : ℂ → ℂ} {t : ℂ} (w g : Polynomial ℂ) (p : Pair)
    (ha : HasDerivAt a (v t) t) (hv : HasDerivAt v (g.eval (a t)) t)
    (he : (v t)^2=w.eval (a t)) :
    HasDerivAt (fun s => ev (a s) (v s) p) (ev (a t) (v t) (diff w g p)) t := by
  have h := FHTMS34.pair_derivative (w.eval (a t)) (g.eval (a t))
    (p.1.derivative.eval (a t)) (p.2.derivative.eval (a t)) ha hv
    (Polynomial.hasDerivAt p.1 (a t)) (Polynomial.hasDerivAt p.2 (a t)) he
  apply h.congr_deriv
  simp only [ev,diff,Polynomial.eval_add,Polynomial.eval_mul]
  ring

end FHTMS37
#print axioms FHTMS37.W_eval
#print axioms FHTMS37.G_eval
#print axioms FHTMS37.ev_add
#print axioms FHTMS37.ev_sub
#print axioms FHTMS37.ev_sc
#print axioms FHTMS37.ev_const
#print axioms FHTMS37.ev_zero
#print axioms FHTMS37.ev_mul
#print axioms FHTMS37.ev_potential
#print axioms FHTMS37.ev_diff

namespace FHTMS38
open FHTMS37

theorem pair_zero_of_branches (p : Pair) (s : Set ℂ) (hs : s.Infinite)
    (h : ∀ x ∈ s, ∃ v : ℂ, v≠0 ∧ ev x v p=0 ∧ ev x (-v) p=0) : p=0 := by
  have hz (x : ℂ) (hx : x ∈ s) : p.1.eval x=0 ∧ p.2.eval x=0 := by
    obtain ⟨v,hv,hp,hm⟩ := h x hx
    apply FHTMS34.pair_separation v _ _ hv hp
    simpa only [ev,neg_mul,sub_eq_add_neg] using hm
  have h1 : p.1=0 := Polynomial.eq_zero_of_infinite_isRoot _ (Set.Infinite.mono (fun x hx => (hz x hx).1) hs)
  have h2 : p.2=0 := Polynomial.eq_zero_of_infinite_isRoot _ (Set.Infinite.mono (fun x hx => (hz x hx).2) hs)
  exact Prod.ext h1 h2

theorem transfer_zero (p : Pair) (s : Set ℂ) (hs : s.Infinite)
    (h : ∀ x ∈ s, ∃ v : ℂ, v≠0 ∧ ev x v p=0 ∧ ev x (-v) p=0) (x v : ℂ) : ev x v p=0 := by
  rw [pair_zero_of_branches p s hs h,ev_zero]

theorem transfer_eq (p q : Pair) (s : Set ℂ) (hs : s.Infinite)
    (h : ∀ x ∈ s, ∃ v : ℂ, v≠0 ∧ ev x v p=ev x v q ∧ ev x (-v) p=ev x (-v) q)
    (x v : ℂ) : ev x v p=ev x v q := by
  apply sub_eq_zero.mp
  rw [← ev_sub]
  apply transfer_zero (p-q) s hs
  intro y hy
  obtain ⟨u,hu,hp,hm⟩ := h y hy
  exact ⟨u,hu,by rw [ev_sub,hp,sub_self],by rw [ev_sub,hm,sub_self]⟩

end FHTMS38
#print axioms FHTMS38.pair_zero_of_branches
#print axioms FHTMS38.transfer_zero
#print axioms FHTMS38.transfer_eq

namespace FHTMS39
open FHTMS37

noncomputable def jet (w g : Polynomial ℂ) (p : Pair) : ℕ → Pair
  | 0 => p
  | n+1 => diff w g (jet w g p n)

noncomputable def stationary (w g : Polynomial ℂ) (q b : Pair) (e : ℂ) : Pair :=
  jet w g b 3 - sc 4 (mul w (q-(Polynomial.C e,0)) (jet w g b 1)) -
    sc 2 (mul w (jet w g q 1) b)

theorem jet_derivative {a v : ℂ → ℂ} {t : ℂ} (w g : Polynomial ℂ) (p : Pair) (n : ℕ)
    (ha : HasDerivAt a (v t) t) (hv : HasDerivAt v (g.eval (a t)) t)
    (he : (v t)^2=w.eval (a t)) :
    HasDerivAt (fun s => ev (a s) (v s) (jet w g p n))
      (ev (a t) (v t) (jet w g p (n+1))) t := by
  exact ev_diff w g (jet w g p n) ha hv he

theorem stationary_eval (w g : Polynomial ℂ) (q b : Pair) (e x v : ℂ) (h : v^2=w.eval x) :
    ev x v (stationary w g q b e)=ev x v (jet w g b 3)-
      4*(ev x v q-e)*ev x v (jet w g b 1)-2*ev x v (jet w g q 1)*ev x v b := by
  simp only [stationary,ev_sub,ev_sc,ev_mul _ _ _ _ _ h,ev_const]
  ring

theorem stationary_transfer (w g : Polynomial ℂ) (q b : Pair) (e : ℂ)
    (s : Set ℂ) (hs : s.Infinite)
    (h : ∀ x ∈ s, ∃ v : ℂ, v≠0 ∧ v^2=w.eval x ∧
      ev x v (stationary w g q b e)=0 ∧ ev x (-v) (stationary w g q b e)=0)
    (x v : ℂ) (he : v^2=w.eval x) :
    ev x v (jet w g b 3)-4*(ev x v q-e)*ev x v (jet w g b 1)-
      2*ev x v (jet w g q 1)*ev x v b=0 := by
  rw [← stationary_eval w g q b e x v he]
  apply FHTMS38.transfer_zero _ s hs
  intro y hy
  obtain ⟨u,hu,_,hp,hm⟩ := h y hy
  exact ⟨u,hu,hp,hm⟩

end FHTMS39
#print axioms FHTMS39.jet_derivative
#print axioms FHTMS39.stationary_eval
#print axioms FHTMS39.stationary_transfer

namespace FHTMS40
open Filter Topology FHTMS37 FHTMS39

theorem pole_stationary_transfer (c d k l w0 : ℂ) (hw : w0≠0) (hl : w0^2= -l)
    (q b : Pair) (e : ℂ) (s : Set ℂ) (hs : s.Infinite)
    (h : ∀ x ∈ s, ∃ v : ℂ, v≠0 ∧
      ev x v (stationary (W c d k l) (G d k l) q b e)=0 ∧
      ev x (-v) (stationary (W c d k l) (G d k l) q b e)=0) :
    ∃ a u : ℂ → ℂ, AnalyticAt ℂ a 0 ∧ a 0=0 ∧
      MeromorphicAt (fun z => 1/a z) 0 ∧
      (∀ᶠ z in 𝓝 (0:ℂ), a z≠0 →
        ev (1/a z) (-u z/(a z)^2) (stationary (W c d k l) (G d k l) q b e)=0) := by
  obtain ⟨a,u,ha,_,ha0,_,hm,_⟩ := FHTMS36.physical_pole_chart c d k l w0 hw hl
  refine ⟨a,u,ha,ha0,hm,Filter.Eventually.of_forall ?_⟩
  intro z _
  exact FHTMS38.transfer_zero _ s hs h _ _

end FHTMS40
#print axioms FHTMS40.pole_stationary_transfer

namespace FHTMS41
open FHTMS37 FHTMS39
open Polynomial (C)

noncomputable def conv (w : Polynomial ℂ) (p q : ℕ → Pair) (n : ℕ) : Pair :=
  ∑ i ∈ Finset.range (n+1), mul w (p i) (q (n-i))

 theorem ev_sum (x v : ℂ) (f : ℕ → Pair) (n : ℕ) :
    ev x v (∑ i ∈ Finset.range n, f i) = ∑ i ∈ Finset.range n, ev x v (f i) := by
  induction n with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, ev_zero]
  | succ n ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, ev_add, ih]

 theorem ev_conv (w : Polynomial ℂ) (p q : ℕ → Pair) (n : ℕ) (x v : ℂ)
    (he : v^2=w.eval x) :
    ev x v (conv w p q n)=∑ i ∈ Finset.range (n+1), ev x v (p i)*ev x v (q (n-i)) := by
  unfold conv
  rw [ev_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact ev_mul x v w _ _ he

noncomputable def next (w g : Polynomial ℂ) (q : Pair) (S : Polynomial ℂ)
    (p : ℕ → Pair) (n : ℕ) : Pair :=
  sc (1/8) ((C (S.coeff (n+1)),0) -
    sc 4 (∑ i ∈ Finset.range n, mul w (p (i+1)) (p (n-i))) -
    sc 2 (conv w p (fun i => jet w g (p i) 2) n) +
    conv w (fun i => jet w g (p i) 1) (fun i => jet w g (p i) 1) n +
    sc 4 (mul w q (conv w p p n)))

set_option maxHeartbeats 2000000 in
 theorem next_eval (w g : Polynomial ℂ) (q : Pair) (S B J H : Polynomial ℂ)
    (p : ℕ → Pair) (n : ℕ) (x v : ℂ) (he : v^2=w.eval x)
    (hb : ∀ i ≤ n, ev x v (p i)=B.coeff i)
    (hj : ∀ i ≤ n, ev x v (jet w g (p i) 1)=J.coeff i)
    (hh : ∀ i ≤ n, ev x v (jet w g (p i) 2)=H.coeff i)
    (h0 : B.coeff 0=1)
    (hi : C 4*(B*B)+Polynomial.X*(C 2*(B*H)-J*J-C (4*ev x v q)*(B*B))=S) :
    ev x v (next w g q S p n)=B.coeff (n+1) := by
  have hc (f f' : ℕ → Pair) (P Q : Polynomial ℂ)
      (hf : ∀ i ≤ n, ev x v (f i)=P.coeff i)
      (hf' : ∀ i ≤ n, ev x v (f' i)=Q.coeff i) :
      ev x v (conv w f f' n)=(P*Q).coeff n := by
    rw [ev_conv w f f' n x v he, Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hf i (by have := Finset.mem_range.mp hi; omega), hf' (n-i) (by omega)]
  have hs : ev x v (∑ i ∈ Finset.range n, mul w (p (i+1)) (p (n-i))) =
      ∑ i ∈ Finset.range n, B.coeff (i+1)*B.coeff (n-i) := by
    rw [ev_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [ev_mul x v w _ _ he, hb (i+1) (by have := Finset.mem_range.mp hi; omega), hb (n-i) (by omega)]
  simp only [next,ev_sc,ev_add,ev_sub,ev_const,ev_mul _ _ _ _ _ he]
  rw [hs, hc p _ B H hb hh, hc _ _ J J hj hj, hc p p B B hb hb]
  have h := FHTMS28.next_from_integral (ev x v q) B J H S h0 hi n
  linear_combination -h/8

end FHTMS41
#print axioms FHTMS41.ev_sum
#print axioms FHTMS41.ev_conv
#print axioms FHTMS41.next_eval

namespace FHTMS42
open FHTMS37

-- A single infinite branch already forces a polynomial norm identity.
 theorem norm_zero (w : Polynomial ℂ) (p : Pair) (s : Set ℂ) (hs : s.Infinite)
    (h : ∀ x ∈ s, ∃ v : ℂ, v^2=w.eval x ∧ ev x v p=0) :
    p.1^2-w*p.2^2=0 := by
  apply Polynomial.eq_zero_of_infinite_isRoot _
  apply Set.Infinite.mono _ hs
  intro x hx
  obtain ⟨v,hv,hz⟩ := h x hx
  change (p.1^2-w*p.2^2).eval x=0
  simp only [Polynomial.eval_sub,Polynomial.eval_pow,Polynomial.eval_mul]
  unfold ev at hz
  rw [← hv]
  have ha : p.1.eval x = -v*p.2.eval x := by linear_combination hz
  rw [ha]
  ring

 theorem norm_identity_transfer (w : Polynomial ℂ) (p : Pair) (s : Set ℂ) (hs : s.Infinite)
    (h : ∀ x ∈ s, ∃ v : ℂ, v^2=w.eval x ∧ ev x v p=0)
    (rigid : ∀ A B : Polynomial ℂ, A^2=w*B^2 → A=0 ∧ B=0) : p=0 := by
  obtain ⟨ha,hb⟩ := rigid p.1 p.2 (sub_eq_zero.mp (norm_zero w p s hs h))
  exact Prod.ext ha hb

-- The dust term rules out a square of a quadratic with vanishing cubic term.
 theorem quadratic_square_obstruction (a b c d : ℂ) (ha : a≠0) (hd : d≠0)
    (h3 : 2*a*b=0) (h1 : 2*b*c=d) : False := by
  have hb : b=0 := (mul_eq_zero.mp h3).resolve_left (mul_ne_zero (by norm_num) ha)
  apply hd
  rw [← h1,hb,mul_zero,zero_mul]

end FHTMS42
#print axioms FHTMS42.norm_zero
#print axioms FHTMS42.norm_identity_transfer
#print axioms FHTMS42.quadratic_square_obstruction

namespace FHTMS43
open FHTMS37 FHTMS39

 theorem jet_actual {a v : ℂ → ℂ} (w g : Polynomial ℂ) (p : Pair)
    (ha : ∀ t, HasDerivAt a (v t) t)
    (hv : ∀ t, HasDerivAt v (g.eval (a t)) t)
    (he : ∀ t, (v t)^2=w.eval (a t)) (n : ℕ) :
    deriv (fun t => ev (a t) (v t) (jet w g p n)) =
      fun t => ev (a t) (v t) (jet w g p (n+1)) := by
  funext t
  exact (jet_derivative w g p n (ha t) (hv t) (he t)).deriv

 theorem stationary_actual {a v : ℂ → ℂ} (w g : Polynomial ℂ) (q b : Pair) (e : ℂ)
    (ha : ∀ t, HasDerivAt a (v t) t)
    (hv : ∀ t, HasDerivAt v (g.eval (a t)) t)
    (he : ∀ t, (v t)^2=w.eval (a t))
    (hz : stationary w g q b e=0) (t : ℂ) :
    deriv (deriv (deriv (fun s => ev (a s) (v s) b))) t -
      4*(ev (a t) (v t) q-e)*deriv (fun s => ev (a s) (v s) b) t -
      2*deriv (fun s => ev (a s) (v s) q) t*ev (a t) (v t) b=0 := by
  have h0 := jet_actual w g b ha hv he 0
  have h1 := jet_actual w g b ha hv he 1
  have h2 := jet_actual w g b ha hv he 2
  have hq := jet_actual w g q ha hv he 0
  change deriv (fun s => ev (a s) (v s) b) = _ at h0
  change deriv (fun s => ev (a s) (v s) q) = _ at hq
  rw [h0,h1,h2,hq,← stationary_eval w g q b e _ _ (he t),hz,ev_zero]

end FHTMS43
#print axioms FHTMS43.jet_actual
#print axioms FHTMS43.stationary_actual

namespace FHTMS44

theorem scaled_selection (m lam delta : ℝ) (hm : 0 < m) (hl : 0 < lam)
    (hd : delta ≠ 0) (q : ℕ → ℂ)
    (hA : q 0 = (((m / Real.sqrt lam) * (m / Real.sqrt lam + 1) : ℝ) : ℂ))
    (hg : q 1 = 0)
    (hv : q 3 = Complex.I * ((delta * (m / Real.sqrt lam) *
      (m / Real.sqrt lam - 1) / 4 : ℝ) : ℂ))
    (S : FHTMS24.LaurentRows q) : m = Real.sqrt lam := by
  have hs : 0 < Real.sqrt lam := Real.sqrt_pos.2 hl
  have hr := FHTMS30.selection_from_rows (m / Real.sqrt lam) delta (div_pos hm hs) hd q hA hg hv S
  calc
    m = 1 * Real.sqrt lam := (div_eq_iff (ne_of_gt hs)).mp hr
    _ = Real.sqrt lam := one_mul _

end FHTMS44
#print axioms FHTMS44.scaled_selection

namespace FHTMS45
open FHTMS37 FHTMS39 FHTMS41

-- Inductive reconstruction on a complex trajectory with a fixed spectral integral.
theorem reconstruct (w g : Polynomial ℂ) (q : Pair) (S : Polynomial ℂ)
    (p : ℕ → Pair) (a v : ℂ → ℂ) (B J H : ℂ → Polynomial ℂ)
    (ha : ∀ t, HasDerivAt a (v t) t)
    (hv : ∀ t, HasDerivAt v (g.eval (a t)) t)
    (he : ∀ t, (v t)^2=w.eval (a t))
    (hbase : p 0=(Polynomial.C 1,0))
    (hrec : ∀ n, p (n+1)=next w g q S p n)
    (h0 : ∀ t, (B t).coeff 0=1)
    (hj : ∀ i t, (J t).coeff i=deriv (fun s => (B s).coeff i) t)
    (hh : ∀ i t, (H t).coeff i=deriv (fun s => (J s).coeff i) t)
    (hi : ∀ t, Polynomial.C 4*(B t*B t)+Polynomial.X*(Polynomial.C 2*(B t*H t)-J t*J t-
      Polynomial.C (4*ev (a t) (v t) q)*(B t*B t))=S) :
    ∀ n t, ev (a t) (v t) (p n)=(B t).coeff n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => intro t; rw [hbase,ev_const,h0]
    | succ n =>
      have hb (i : ℕ) (hi' : i ≤ n) : ∀ t, ev (a t) (v t) (p i)=(B t).coeff i :=
        ih i (by omega)
      have hJ (i : ℕ) (hi' : i ≤ n) (t : ℂ) :
          ev (a t) (v t) (jet w g (p i) 1)=(J t).coeff i := by
        rw [hj, ← (jet_derivative w g (p i) 0 (ha t) (hv t) (he t)).deriv]
        congr 1
        funext s
        exact hb i hi' s
      have hH (i : ℕ) (hi' : i ≤ n) (t : ℂ) :
          ev (a t) (v t) (jet w g (p i) 2)=(H t).coeff i := by
        rw [hh, ← (jet_derivative w g (p i) 1 (ha t) (hv t) (he t)).deriv]
        congr 1
        funext s
        exact hJ i hi' s
      intro t
      rw [hrec]
      exact next_eval w g q S (B t) (J t) (H t) p n (a t) (v t) (he t)
        (fun i hi' => hb i hi' t) (fun i hi' => hJ i hi' t) (fun i hi' => hH i hi' t) (h0 t) (hi t)

end FHTMS45
#print axioms FHTMS45.reconstruct

namespace FHTMS46
open FHTMS37

theorem norm_transfer_both (w : Polynomial ℂ) (p : Pair) (s : Set ℂ) (hs : s.Infinite)
    (h : ∀ x ∈ s, ∃ v : ℂ, v^2=w.eval x ∧ ev x v p=0)
    (x v : ℂ) (he : v^2=w.eval x) : ev x v p * ev x (-v) p=0 := by
  have hn := congrArg (fun P : Polynomial ℂ => P.eval x) (FHTMS42.norm_zero w p s hs h)
  simp only [Polynomial.eval_sub,Polynomial.eval_pow,Polynomial.eval_mul,Polynomial.eval_zero] at hn
  unfold ev
  rw [← he] at hn
  linear_combination hn

theorem norm_transfer_nonzero (w : Polynomial ℂ) (p : Pair) (s : Set ℂ) (hs : s.Infinite)
    (h : ∀ x ∈ s, ∃ v : ℂ, v^2=w.eval x ∧ ev x v p=0)
    (x v : ℂ) (he : v^2=w.eval x) (hn : ev x (-v) p ≠ 0) : ev x v p=0 :=
  (mul_eq_zero.mp (norm_transfer_both w p s hs h x v he)).resolve_right hn

end FHTMS46
#print axioms FHTMS46.norm_transfer_both
#print axioms FHTMS46.norm_transfer_nonzero

namespace FHTMS47
open Filter Topology FHTMS37 FHTMS39

theorem pole_differential (c d k l w0 : ℂ) (hw : w0≠0) (hl : w0^2= -l)
    (q b : Pair) (e : ℂ) (hz : stationary (W c d k l) (G d k l) q b e=0) :
    ∃ a u : ℂ → ℂ, AnalyticAt ℂ a 0 ∧ a 0=0 ∧ MeromorphicAt (fun z => 1/a z) 0 ∧
      (∀ᶠ z in 𝓝 (0:ℂ), a z≠0 →
        ∀ n, HasDerivAt (fun t => ev (1/a t) (-u t/(a t)^2) (jet (W c d k l) (G d k l) b n))
          (ev (1/a z) (-u z/(a z)^2) (jet (W c d k l) (G d k l) b (n+1))) z ∧
        ev (1/a z) (-u z/(a z)^2) (stationary (W c d k l) (G d k l) q b e)=0) := by
  obtain ⟨a,u,ha,_,ha0,_,hm,h⟩ := FHTMS36.physical_pole_chart c d k l w0 hw hl
  refine ⟨a,u,ha,ha0,hm,?_⟩
  filter_upwards [h] with z hzn
  intro hn
  obtain ⟨hd,hv,he⟩ := hzn hn
  intro n
  refine ⟨?_,by rw [hz,ev_zero]⟩
  apply jet_derivative
  · exact hd
  · rw [G_eval]; exact hv
  · rw [W_eval]; exact he

end FHTMS47
#print axioms FHTMS47.pole_differential

namespace FHTMS48
open FHTMS37 FHTMS39

theorem stationary_pair_zero (w g : Polynomial ℂ) (q b : Pair) (e : ℂ)
    (s : Set ℂ) (hs : s.Infinite)
    (h : ∀ x ∈ s, ∃ v : ℂ, v≠0 ∧ v^2=w.eval x ∧
      (ev x v (jet w g b 3)-4*(ev x v q-e)*ev x v (jet w g b 1)-2*ev x v (jet w g q 1)*ev x v b=0) ∧
      (ev x (-v) (jet w g b 3)-4*(ev x (-v) q-e)*ev x (-v) (jet w g b 1)-2*ev x (-v) (jet w g q 1)*ev x (-v) b=0)) :
    stationary w g q b e=0 := by
  apply FHTMS38.pair_zero_of_branches _ s hs
  intro x hx
  obtain ⟨v,hv,he,hp,hm⟩ := h x hx
  have hen : (-v)^2=w.eval x := by rw [neg_sq,he]
  exact ⟨v,hv,(stationary_eval w g q b e x v he).trans hp,
    (stationary_eval w g q b e x (-v) hen).trans hm⟩

end FHTMS48
#print axioms FHTMS48.stationary_pair_zero

namespace FHTMS49
open FHTMS37 FHTMS39 FHTMS41

set_option maxHeartbeats 2000000 in
theorem next_congr (w g : Polynomial ℂ) (q : Pair) (S : Polynomial ℂ)
    (p r : ℕ → Pair) (n : ℕ) (h : ∀ i ≤ n, p i = r i) :
    next w g q S p n = next w g q S r n := by
  have hc (f f' : Pair → Pair) :
      conv w (fun i => f (p i)) (fun i => f' (p i)) n =
      conv w (fun i => f (r i)) (fun i => f' (r i)) n := by
    unfold conv
    apply Finset.sum_congr rfl
    intro i hi
    have hh := Finset.mem_range.mp hi
    simp only [h i (by omega), h (n-i) (by omega)]
  have hs : (∑ i ∈ Finset.range n, mul w (p (i+1)) (p (n-i))) =
      ∑ i ∈ Finset.range n, mul w (r (i+1)) (r (n-i)) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hh := Finset.mem_range.mp hi
    rw [h (i+1) (by omega), h (n-i) (by omega)]
  unfold next
  have h2 : conv w p (fun i => jet w g (p i) 2) n =
      conv w r (fun i => jet w g (r i) 2) n := hc id (fun b => jet w g b 2)
  have h1 := hc (fun b => jet w g b 1) (fun b => jet w g b 1)
  have h0 : conv w p p n = conv w r r n := hc id id
  rw [hs, h2, h1, h0]

noncomputable def coefficients (w g : Polynomial ℂ) (q : Pair) (S : Polynomial ℂ) (n : ℕ) : Pair :=
  match n with
  | 0 => (Polynomial.C 1,0)
  | k+1 => next w g q S (fun i => if _h : i < k+1 then coefficients w g q S i else 0) k
termination_by n

theorem coefficients_zero (w g : Polynomial ℂ) (q : Pair) (S : Polynomial ℂ) :
    coefficients w g q S 0 = (Polynomial.C 1,0) := by
  rw [coefficients]

theorem coefficients_succ (w g : Polynomial ℂ) (q : Pair) (S : Polynomial ℂ) (n : ℕ) :
    coefficients w g q S (n+1) = next w g q S (coefficients w g q S) n := by
  rw [coefficients]
  apply next_congr
  intro i hi
  simp [show i < n+1 by omega]

end FHTMS49
#print axioms FHTMS49.next_congr
#print axioms FHTMS49.coefficients_zero
#print axioms FHTMS49.coefficients_succ

namespace FHTMS50
open FHTMS37 FHTMS39 FHTMS41 FHTMS49

theorem canonical_reconstruction (w g : Polynomial ℂ) (q : Pair) (S : Polynomial ℂ)
    (a v : ℂ → ℂ) (B J H : ℂ → Polynomial ℂ)
    (ha : ∀ t, HasDerivAt a (v t) t)
    (hv : ∀ t, HasDerivAt v (g.eval (a t)) t)
    (he : ∀ t, (v t)^2=w.eval (a t))
    (h0 : ∀ t, (B t).coeff 0=1)
    (hj : ∀ i t, (J t).coeff i=deriv (fun s => (B s).coeff i) t)
    (hh : ∀ i t, (H t).coeff i=deriv (fun s => (J s).coeff i) t)
    (hi : ∀ t, Polynomial.C 4*(B t*B t)+Polynomial.X*(Polynomial.C 2*(B t*H t)-J t*J t-
      Polynomial.C (4*ev (a t) (v t) q)*(B t*B t))=S) :
    ∀ n t, ev (a t) (v t) (coefficients w g q S n)=(B t).coeff n := by
  exact FHTMS45.reconstruct w g q S (coefficients w g q S) a v B J H ha hv he
    (coefficients_zero w g q S) (coefficients_succ w g q S) h0 hj hh hi

theorem terminal_pair (w g : Polynomial ℂ) (q : Pair) (S : Polynomial ℂ) (n : ℕ)
    (s : Set ℂ) (hs : s.Infinite)
    (h : ∀ x ∈ s, ∃ v : ℂ, v ≠ 0 ∧ ev x v (coefficients w g q S n)=0 ∧
      ev x (-v) (coefficients w g q S n)=0) : coefficients w g q S n=0 :=
  FHTMS38.pair_zero_of_branches _ s hs h

end FHTMS50
#print axioms FHTMS50.canonical_reconstruction
#print axioms FHTMS50.terminal_pair

namespace FHTMS51
open Filter Topology FHTMS37 FHTMS39

theorem branch_stationary_pole (c d k l w0 : ℂ) (hw : w0≠0) (hl : w0^2= -l)
    (q b : Pair) (e : ℂ) (s : Set ℂ) (hs : s.Infinite)
    (h : ∀ x ∈ s, ∃ v : ℂ, v≠0 ∧ v^2=(W c d k l).eval x ∧
      ev x v (stationary (W c d k l) (G d k l) q b e)=0 ∧
      ev x (-v) (stationary (W c d k l) (G d k l) q b e)=0) :
    ∃ a u : ℂ → ℂ, AnalyticAt ℂ a 0 ∧ a 0=0 ∧ MeromorphicAt (fun z => 1/a z) 0 ∧
      (∀ᶠ z in 𝓝 (0:ℂ), a z≠0 →
        ∀ n, HasDerivAt (fun t => ev (1/a t) (-u t/(a t)^2) (jet (W c d k l) (G d k l) b n))
          (ev (1/a z) (-u z/(a z)^2) (jet (W c d k l) (G d k l) b (n+1))) z ∧
        ev (1/a z) (-u z/(a z)^2) (stationary (W c d k l) (G d k l) q b e)=0) := by
  apply FHTMS47.pole_differential c d k l w0 hw hl q b e
  apply FHTMS38.pair_zero_of_branches _ s hs
  intro x hx
  obtain ⟨v,hv,_,hp,hm⟩ := h x hx
  exact ⟨v,hv,hp,hm⟩

end FHTMS51
#print axioms FHTMS51.branch_stationary_pole

namespace FHTMS52

-- Only the three relevant Laurent columns are needed for mass selection.
theorem three_column_selection (r D : ℝ) (hr : 0 < r) (hD : D ≠ 0)
    (q : ℕ → ℂ) (b : ℕ → ℕ → ℂ)
    (hA : q 0 = ((r*(r+1) : ℝ) : ℂ)) (hg : q 1=0)
    (hv : q 3=Complex.I*((-D*r*(r-1)/4 : ℝ) : ℂ))
    (h0 : b 0 0=1) (h1 : b 0 1=0) (h3 : b 0 3=0)
    (ht : ∃ N : ℕ, 1 ≤ N ∧ b N 0=0 ∧ b N 3=0)
    (h : ∀ j s : ℕ, s=0 ∨ s=1 ∨ s=3 →
      4*((s : ℂ)-2*((j : ℂ)+1))*b (j+1) s = FHTMS24.rhs (2*(j : ℂ)) q (b j) s) : r=1 := by
  have gap : ∀ j, b j 1=0 := by
    intro j
    induction j with
    | zero => exact h1
    | succ j ih =>
      have hh := h j 1 (Or.inr (Or.inl rfl))
      rw [FHTMS24.rhs_one _ _ _ hg,ih,mul_zero] at hh
      have hn : 4*((1 : ℂ)-2*((j : ℂ)+1)) ≠ 0 := by
        intro hz
        have hh' := congrArg Complex.re hz
        simp [Complex.mul_re, Complex.sub_re, Complex.add_re] at hh'
        have hj : 0 ≤ (j : ℝ) := by positivity
        linarith
      exact (mul_eq_zero.mp hh).resolve_left hn
  have even (j : ℕ) : 2*((j : ℂ)+1)*b (j+1) 0 =
      (2*(j : ℂ)+1)*(q 0-(j : ℂ)*((j : ℂ)+1))*b j 0 := by
    have hh := h j 0 (Or.inl rfl)
    rw [FHTMS24.rhs_zero] at hh
    push_cast at hh
    linear_combination -hh/4
  have odd (j : ℕ) : 4*(2*(j : ℂ)-1)*b (j+1) 3 =
      (2*(j : ℂ)-2)*(4*q 0-(2*(j : ℂ)-3)*(2*(j : ℂ)-1))*b j 3+
      (8*(j : ℂ)-2)*q 3*b j 0 := by
    have hh := h j 3 (Or.inr (Or.inr rfl))
    rw [FHTMS24.rhs_three _ _ _ hg (gap j)] at hh
    push_cast at hh
    linear_combination -hh
  obtain ⟨N,hN,hc,hd⟩ := ht
  refine FHTMS10.complex_dust_selection r D hr hD (fun j => b j 0) (fun j => b j 3)
    N hN h0 ?_ hc hd ?_ ?_
  · rw [← hv]
    have hh := odd 0
    rw [h3] at hh
    simp only [Nat.cast_zero,zero_add] at hh
    linear_combination -hh/4
  · intro j
    rw [← hA]
    exact even j
  · intro j _
    rw [← hA,← hv]
    exact odd j

end FHTMS52
#print axioms FHTMS52.three_column_selection

namespace FHTMS53
open FHTMS37

-- Two distinct velocities on the same nonzero energy fiber are opposite.
theorem opposite_velocity (v u : ℂ) (h : v^2=u^2) (hne : v≠u) : u = -v := by
  have hp : (v-u)*(v+u)=0 := by linear_combination h
  have hs := (mul_eq_zero.mp hp).resolve_left (sub_ne_zero.mpr hne)
  linear_combination hs

theorem fiber_transfer (w : Polynomial ℂ) (p : Pair) (s : Set ℂ) (hs : s.Infinite)
    (h : ∀ x ∈ s, ∃ v u : ℂ, v≠u ∧ v^2=w.eval x ∧ u^2=w.eval x ∧
      ev x v p=0 ∧ ev x u p=0) : p=0 := by
  apply FHTMS38.pair_zero_of_branches p s hs
  intro x hx
  obtain ⟨v,u,hne,hv,hu,hp,hq⟩ := h x hx
  have ho := opposite_velocity v u (hv.trans hu.symm) hne
  have hn : v≠0 := by
    intro hz
    apply hne
    rw [ho,hz,neg_zero]
  exact ⟨v,hn,hp,by rw [← ho]; exact hq⟩

end FHTMS53
#print axioms FHTMS53.opposite_velocity
#print axioms FHTMS53.fiber_transfer

namespace FHTMS54
open FHTMS37

-- An odd-degree residual factor obstructs a polynomial norm identity.
theorem odd_degree_norm (w A B : Polynomial ℂ) (hw : w≠0)
    (hodd : w.natDegree % 2=1) (h : A^2=w*B^2) : A=0 ∧ B=0 := by
  by_cases hb : B=0
  · subst B
    simp at h
    exact ⟨h,rfl⟩
  have ha : A≠0 := by
    intro hz
    subst A
    exact (mul_ne_zero hw (pow_ne_zero 2 hb)) (by simpa using h.symm)
  have hd := congrArg Polynomial.natDegree h
  rw [Polynomial.natDegree_pow, Polynomial.natDegree_mul hw (pow_ne_zero 2 hb),
    Polynomial.natDegree_pow] at hd
  omega

theorem residual_norm (w f g A B : Polynomial ℂ) (hf : f≠0) (hg : g≠0)
    (ho : g.natDegree % 2=1) (hw : w=f^2*g) (h : A^2=w*B^2) : A=0 ∧ B=0 := by
  have hh : A^2=g*(f*B)^2 := by rw [h,hw]; ring
  obtain ⟨ha,hb⟩ := odd_degree_norm g A (f*B) hg ho hh
  exact ⟨ha,(mul_eq_zero.mp hb).resolve_left hf⟩

end FHTMS54
#print axioms FHTMS54.odd_degree_norm
#print axioms FHTMS54.residual_norm

namespace FHTMS55
open Polynomial (C X)

-- The shifted Euler operator acts diagonally on normalized Laurent rows.
noncomputable def E (p : ℂ) (b : Polynomial ℂ) : Polynomial ℂ := X*b.derivative-C p*b

theorem E_coeff (p : ℂ) (b : Polynomial ℂ) (s : ℕ) :
    (E p b).coeff s=((s:ℂ)-p)*b.coeff s := by
  cases s with
  | zero => simp [E]
  | succ s =>
    simp [E,Polynomial.coeff_X_mul,Polynomial.coeff_derivative,Polynomial.coeff_C_mul]
    ring

theorem E_three (p : ℂ) (b : Polynomial ℂ) (s : ℕ) :
    (E (p+2) (E (p+1) (E p b))).coeff s =
      ((s:ℂ)-p-2)*((s:ℂ)-p-1)*((s:ℂ)-p)*b.coeff s := by
  rw [E_coeff,E_coeff,E_coeff]
  ring

theorem row_from_polynomial (j s : ℕ) (q b c : Polynomial ℂ)
    (h : 4*((E (2*((j:ℂ)+1)) c).coeff s) =
      FHTMS24.rhs (2*(j:ℂ)) q.coeff b.coeff s) :
    4*((s:ℂ)-2*((j:ℂ)+1))*c.coeff s =
      FHTMS24.rhs (2*(j:ℂ)) q.coeff b.coeff s := by
  rw [E_coeff] at h
  linear_combination h

end FHTMS55
#print axioms FHTMS55.E_coeff
#print axioms FHTMS55.E_three
#print axioms FHTMS55.row_from_polynomial

namespace FHTMS56
open FHTMS55

theorem polynomial_row_selection (r D : ℝ) (hr : 0<r) (hD : D≠0)
    (q : Polynomial ℂ) (b : ℕ → Polynomial ℂ)
    (hA : q.coeff 0=((r*(r+1):ℝ):ℂ)) (hg : q.coeff 1=0)
    (hv : q.coeff 3=Complex.I*((-D*r*(r-1)/4:ℝ):ℂ))
    (h0 : b 0=Polynomial.C 1) (ht : ∃ N : ℕ, 1≤N ∧ b N=0)
    (h : ∀ j s : ℕ, s=0 ∨ s=1 ∨ s=3 →
      4*(E (2*((j:ℂ)+1)) (b (j+1))).coeff s =
        FHTMS24.rhs (2*(j:ℂ)) q.coeff (b j).coeff s) : r=1 := by
  apply FHTMS52.three_column_selection r D hr hD q.coeff (fun j => (b j).coeff) hA hg hv
  · simp [h0]
  · rw [h0, Polynomial.C_1]
    simp [Polynomial.coeff_one]
  · rw [h0, Polynomial.C_1]
    simp [Polynomial.coeff_one]
  · obtain ⟨N,hN,hz⟩ := ht
    exact ⟨N,hN,by simp [hz],by simp [hz]⟩
  · intro j s hs
    exact row_from_polynomial j s q (b j) (b (j+1)) (h j s hs)

end FHTMS56
#print axioms FHTMS56.polynomial_row_selection


namespace FHTMS57
-- A quartic square with vanishing cubic coefficient has vanishing linear coefficient.
theorem quartic_square_obstruction (u v w D L : ℂ) (hL : L ≠ 0)
    (h4 : u^2 = -L) (h3 : 2*u*v = 0) (h1 : 2*v*w = D) : D = 0 := by
  have hu : u ≠ 0 := by
    intro hz
    apply hL
    simpa [hz] using h4.symm
  have hv : v = 0 := by
    rcases mul_eq_zero.mp h3 with hh | hh
    · exact False.elim ((mul_ne_zero (by norm_num) hu) hh)
    · exact hh
  simpa [hv] using h1.symm

theorem quartic_square_impossible (u v w D L : ℂ) (hL : L ≠ 0) (hD : D ≠ 0)
    (h4 : u^2 = -L) (h3 : 2*u*v = 0) (h1 : 2*v*w = D) : False :=
  hD (quartic_square_obstruction u v w D L hL h4 h3 h1)
end FHTMS57
#print axioms FHTMS57.quartic_square_obstruction
#print axioms FHTMS57.quartic_square_impossible

namespace FHTMS58
open FHTMS37
-- Two distinct velocities on each regular fiber suffice for global transfer.
theorem distinct_fiber_zero (w : Polynomial ℂ) (p : Pair) (s : Set ℂ)
    (hs : s.Infinite) (h : ∀ x ∈ s, ∃ v u : ℂ, v ≠ u ∧
      v^2 = w.eval x ∧ u^2 = w.eval x ∧ ev x v p = 0 ∧ ev x u p = 0) : p = 0 := by
  apply FHTMS38.pair_zero_of_branches p s hs
  intro x hx
  obtain ⟨v,u,hn,hv,hu,hp,hq⟩ := h x hx
  have ho := FHTMS53.opposite_velocity v u (hv.trans hu.symm) hn
  have hvn : v ≠ 0 := by
    intro hz
    apply hn
    rw [ho,hz,neg_zero]
  exact ⟨v,hvn,hp,by rw [← ho]; exact hq⟩
end FHTMS58
#print axioms FHTMS58.distinct_fiber_zero

namespace FHTMS59
open FHTMS55
-- Multiplication by the shifted Euler factors gives the full third derivative row.
theorem third_row_balance (p : ℂ) (b c : Polynomial ℂ) (s : ℕ)
    (h : E (p+2) (E (p+1) (E p b)) = c) :
    c.coeff s = ((s:ℂ)-p-2)*((s:ℂ)-p-1)*((s:ℂ)-p)*b.coeff s := by
  rw [← h,E_three]

theorem first_row_balance (p : ℂ) (b c : Polynomial ℂ) (s : ℕ)
    (h : E p b = c) : c.coeff s = ((s:ℂ)-p)*b.coeff s := by
  rw [← h,E_coeff]
end FHTMS59
#print axioms FHTMS59.third_row_balance
#print axioms FHTMS59.first_row_balance

namespace FHTMS60
-- The pole coefficient forces the physical mass once the odd term vanishes.
theorem physical_odd_rigidity (m l D : ℝ) (hm : 0 < m) (hl : 0 < l)
    (hD : D ≠ 0) (h : D*(m/Real.sqrt l)*(m/Real.sqrt l-1)=0) : m=Real.sqrt l := by
  have hs : 0 < Real.sqrt l := Real.sqrt_pos.2 hl
  have hr : 0 < m/Real.sqrt l := div_pos hm hs
  have hz := (mul_eq_zero.mp h).resolve_left (mul_ne_zero hD (ne_of_gt hr))
  have he : m/Real.sqrt l = 1 := sub_eq_zero.mp hz
  simpa only [one_mul] using (div_eq_iff (ne_of_gt hs)).mp he
end FHTMS60
#print axioms FHTMS60.physical_odd_rigidity

namespace FHTMS61
-- A Bezout reduction turns a rational square into a polynomial square.
theorem bezout_square (W A B U V : Polynomial ℂ)
    (hn : A^2=W*B^2) (hb : U*A+V*B=1) :
    W=(U*W*B+V*A)^2 := by
  calc
    W = W*(U*A+V*B)^2 := by rw [hb]; ring
    _ = (U*W*B+V*A)^2 := by
      linear_combination (U^2*W-V^2)*hn

theorem reduced_norm_impossible (W A B U V : Polynomial ℂ)
    (hn : A^2=W*B^2) (hb : U*A+V*B=1)
    (hs : ∀ P : Polynomial ℂ, W≠P^2) : False :=
  hs _ (bezout_square W A B U V hn hb)

-- Cancellation of a common factor preserves the norm identity.
theorem cancel_norm (W A B H : Polynomial ℂ) (hh : H≠0)
    (hn : (H*A)^2=W*(H*B)^2) : A^2=W*B^2 := by
  have hz : H^2*(A^2-W*B^2)=0 := by linear_combination hn
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (pow_ne_zero 2 hh))

theorem factored_norm_impossible (W A B H U V : Polynomial ℂ) (hh : H≠0)
    (hn : (H*A)^2=W*(H*B)^2) (hb : U*A+V*B=1)
    (hs : ∀ P : Polynomial ℂ, W≠P^2) : False :=
  reduced_norm_impossible W A B U V (cancel_norm W A B H hh hn) hb hs
end FHTMS61
#print axioms FHTMS61.bezout_square
#print axioms FHTMS61.reduced_norm_impossible
#print axioms FHTMS61.cancel_norm
#print axioms FHTMS61.factored_norm_impossible

namespace FHTMS62
open FHTMS37
-- A single branch suffices once reduced factors and nonsquareness are established.
theorem single_branch_transfer (w : Polynomial ℂ) (p : Pair) (s : Set ℂ)
    (hs : s.Infinite) (h : ∀ x ∈ s, ∃ v : ℂ, v^2=w.eval x ∧ ev x v p=0)
    (hn : ∀ P : Polynomial ℂ, w≠P^2)
    (hf : p≠0 → ∃ H A B U V : Polynomial ℂ, H≠0 ∧
      p.1=H*A ∧ p.2=H*B ∧ U*A+V*B=1) : p=0 := by
  by_contra hp
  obtain ⟨H,A,B,U,V,hH,hA,hB,hbez⟩ := hf hp
  have hz := sub_eq_zero.mp (FHTMS42.norm_zero w p s hs h)
  rw [hA,hB] at hz
  exact FHTMS61.factored_norm_impossible w A B H U V hH hz hbez hn
end FHTMS62
#print axioms FHTMS62.single_branch_transfer

namespace FHTMS63
open FHTMS37 FHTMS39
-- Transfer all differential orders of a zero pair to every physical chart.
theorem zero_jet (w g : Polynomial ℂ) (n : ℕ) : jet w g 0 n=0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change diff w g (jet w g 0 n)=0
    rw [ih]
    simp [diff]

theorem transferred_zero_jet (w g : Polynomial ℂ) (p : Pair) (s : Set ℂ)
    (hs : s.Infinite) (h : ∀ x ∈ s, ∃ v : ℂ, v≠0 ∧ ev x v p=0 ∧ ev x (-v) p=0)
    (x v : ℂ) (n : ℕ) : ev x v (jet w g p n)=0 := by
  rw [FHTMS38.pair_zero_of_branches p s hs h,zero_jet,ev_zero]
end FHTMS63
#print axioms FHTMS63.zero_jet
#print axioms FHTMS63.transferred_zero_jet

namespace FHTMS64
-- The physical selection follows directly from the three extracted rows.
theorem physical_three_columns (m l D : ℝ) (hm : 0 < m) (hl : 0 < l) (hD : D ≠ 0)
    (q : ℕ → ℂ) (b : ℕ → ℕ → ℂ)
    (hA : q 0 = (((m / Real.sqrt l) * (m / Real.sqrt l + 1) : ℝ) : ℂ))
    (hg : q 1=0)
    (hv : q 3 = Complex.I * ((-D * (m / Real.sqrt l) * (m / Real.sqrt l - 1) / 4 : ℝ) : ℂ))
    (h0 : b 0 0=1) (h1 : b 0 1=0) (h3 : b 0 3=0)
    (ht : ∃ N : ℕ, 1≤N ∧ b N 0=0 ∧ b N 3=0)
    (h : ∀ j s : ℕ, s=0 ∨ s=1 ∨ s=3 →
      4*((s:ℂ)-2*((j:ℂ)+1))*b (j+1) s=FHTMS24.rhs (2*(j:ℂ)) q (b j) s) :
    m=Real.sqrt l := by
  have hs := Real.sqrt_pos.2 hl
  have hr := FHTMS52.three_column_selection (m/Real.sqrt l) D (div_pos hm hs) hD
    q b hA hg hv h0 h1 h3 ht h
  calc
    m = 1 * Real.sqrt l := (div_eq_iff (ne_of_gt hs)).mp hr
    _ = Real.sqrt l := one_mul _
end FHTMS64
#print axioms FHTMS64.physical_three_columns


namespace FHTMS65
open FHTMS37
-- Extract the Bezout factors using the Euclidean algorithm, rather than assuming them.
theorem bezout_factors (p : Pair) (hp : p ≠ 0) :
    ∃ H A B U V : Polynomial ℂ, H ≠ 0 ∧ p.1=H*A ∧ p.2=H*B ∧ U*A+V*B=1 := by
  let H := EuclideanDomain.gcd p.1 p.2
  have hleft : H ∣ p.1 := EuclideanDomain.gcd_dvd_left _ _
  have hright : H ∣ p.2 := EuclideanDomain.gcd_dvd_right _ _
  have hH : H ≠ 0 := by
    intro hz
    apply hp
    apply Prod.ext
    · simpa [hz] using hleft
    · simpa [hz] using hright
  obtain ⟨A,hA⟩ := hleft
  obtain ⟨B,hB⟩ := hright
  let U := EuclideanDomain.gcdA p.1 p.2
  let V := EuclideanDomain.gcdB p.1 p.2
  have hb : H = p.1*U+p.2*V := EuclideanDomain.gcd_eq_gcd_ab _ _
  rw [hA,hB] at hb
  have hz : H*(U*A+V*B-1)=0 := by linear_combination -hb
  exact ⟨H,A,B,U,V,hH,hA,hB,sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hH)⟩

theorem unconditional_single_branch (w : Polynomial ℂ) (p : Pair) (s : Set ℂ)
    (hs : s.Infinite) (h : ∀ x ∈ s, ∃ v : ℂ, v^2=w.eval x ∧ ev x v p=0)
    (hn : ∀ P : Polynomial ℂ, w≠P^2) : p=0 := by
  exact FHTMS62.single_branch_transfer w p s hs h hn (bezout_factors p)
end FHTMS65
#print axioms FHTMS65.bezout_factors
#print axioms FHTMS65.unconditional_single_branch

namespace FHTMS66
open FHTMS37 FHTMS39
-- The stationary identity transfers from one branch to every regular complex fiber.
theorem stationary_single_branch (w g : Polynomial ℂ) (q b : Pair) (e : ℂ)
    (s : Set ℂ) (hs : s.Infinite)
    (h : ∀ x ∈ s, ∃ v : ℂ, v^2=w.eval x ∧ ev x v (stationary w g q b e)=0)
    (hn : ∀ P : Polynomial ℂ, w≠P^2) (x v : ℂ) (he : v^2=w.eval x) :
    ev x v (jet w g b 3)-4*(ev x v q-e)*ev x v (jet w g b 1)-
      2*ev x v (jet w g q 1)*ev x v b=0 := by
  rw [← stationary_eval w g q b e x v he,
    FHTMS65.unconditional_single_branch w _ s hs h hn,ev_zero]
end FHTMS66
#print axioms FHTMS66.stationary_single_branch

namespace FHTMS67
open FHTMS37 FHTMS39
-- A zero stationary pair implies all differentiated stationary identities.
theorem stationary_all_orders (w g : Polynomial ℂ) (q b : Pair) (e : ℂ)
    (s : Set ℂ) (hs : s.Infinite)
    (h : ∀ x ∈ s, ∃ v : ℂ, v^2=w.eval x ∧ ev x v (stationary w g q b e)=0)
    (hn : ∀ P : Polynomial ℂ, w≠P^2) (x v : ℂ) (n : ℕ) :
    ev x v (jet w g (stationary w g q b e) n)=0 := by
  rw [FHTMS65.unconditional_single_branch w _ s hs h hn,FHTMS63.zero_jet,ev_zero]
end FHTMS67
#print axioms FHTMS67.stationary_all_orders

namespace FHTMS68
open Polynomial (C X)
open FHTMS37

theorem W_degree_bound (c d k l : ℂ) : (W c d k l).natDegree ≤ 4 := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.2
  intro n hn
  have h0 : n ≠ 0 := by omega
  have h1 : n ≠ 1 := by omega
  have h2 : n ≠ 2 := by omega
  have h4 : n ≠ 4 := by omega
  simp [W, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C, h0, h2, h4, Ne.symm h1]

theorem square_degree_bound (c d k l : ℂ) (P : Polynomial ℂ)
    (h : W c d k l = P^2) : P.natDegree ≤ 2 := by
  have hd := W_degree_bound c d k l
  rw [h, Polynomial.natDegree_pow] at hd
  omega
end FHTMS68
#print axioms FHTMS68.W_degree_bound
#print axioms FHTMS68.square_degree_bound

namespace FHTMS69
open Polynomial (C X)

theorem quadratic_representation (P : Polynomial ℂ) (h : P.natDegree ≤ 2) :
    P = C (P.coeff 0) + C (P.coeff 1)*X + C (P.coeff 2)*X^2 := by
  ext n
  rcases n with _ | n
  · simp
  rcases n with _ | n
  · simp
  rcases n with _ | n
  · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  have hz : P.coeff (n+3) = 0 := Polynomial.natDegree_le_iff_coeff_eq_zero.1 h _ (by omega)
  simpa [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C] using hz
end FHTMS69
#print axioms FHTMS69.quadratic_representation

namespace FHTMS70
open FHTMS37 FHTMS39

theorem stationary_pair_zero (w g : Polynomial ℂ) (q b : Pair) (e : ℂ)
    (s : Set ℂ) (hs : s.Infinite)
    (h : ∀ x ∈ s, ∃ v : ℂ, v^2=w.eval x ∧ ev x v (stationary w g q b e)=0)
    (hn : ∀ P : Polynomial ℂ, w≠P^2) : stationary w g q b e=0 :=
  FHTMS65.unconditional_single_branch w _ s hs h hn
end FHTMS70
#print axioms FHTMS70.stationary_pair_zero

namespace FHTMS71
open FHTMS55

theorem shifted_product (p q : ℂ) (A B : Polynomial ℂ) :
    E (p+q) (A*B) = E p A*B+A*E q B := by
  simp only [E, Polynomial.derivative_mul, Polynomial.C_add]
  ring
end FHTMS71
#print axioms FHTMS71.shifted_product

namespace FHTMS72
open Polynomial (C X)
open FHTMS37

-- Explicit coefficient extraction from a quadratic square.
theorem quadratic_square (u v w : ℂ) :
    (C w+C v*X+C u*X^2)^2 =
      C (w^2)+C (2*v*w)*X+C (v^2+2*u*w)*X^2+
        C (2*u*v)*X^3+C (u^2)*X^4 := by
  simp only [Polynomial.C_add, Polynomial.C_mul, Polynomial.C_pow]
  norm_num <;> ring

theorem W_nonsquare (c d k l : ℂ) (hd : d ≠ 0) (hl : l ≠ 0)
    (P : Polynomial ℂ) : W c d k l ≠ P^2 := by
  intro h
  have hp := FHTMS69.quadratic_representation P (FHTMS68.square_degree_bound c d k l P h)
  have hh : W c d k l = (C (P.coeff 0)+C (P.coeff 1)*X+C (P.coeff 2)*X^2)^2 := by
    rw [← hp]; exact h
  rw [quadratic_square] at hh
  have h4 := congrArg (fun Q : Polynomial ℂ => Q.coeff 4) hh
  have h3 := congrArg (fun Q : Polynomial ℂ => Q.coeff 3) hh
  have h1 := congrArg (fun Q : Polynomial ℂ => Q.coeff 1) hh
  simp [W, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at h4 h3 h1
  exact FHTMS57.quartic_square_impossible (P.coeff 2) (P.coeff 1) (P.coeff 0) d l hl hd h4.symm h3.symm h1.symm
end FHTMS72
#print axioms FHTMS72.quadratic_square
#print axioms FHTMS72.W_nonsquare

namespace FHTMS73
open FHTMS37 FHTMS39

theorem physical_branch_zero (c d k l : ℂ) (hd : d ≠ 0) (hl : l ≠ 0)
    (p : Pair) (s : Set ℂ) (hs : s.Infinite)
    (h : ∀ x ∈ s, ∃ v : ℂ, v^2=(W c d k l).eval x ∧ ev x v p=0) : p=0 :=
  FHTMS65.unconditional_single_branch _ p s hs h (FHTMS72.W_nonsquare c d k l hd hl)

theorem physical_stationary_zero (c d k l : ℂ) (hd : d ≠ 0) (hl : l ≠ 0)
    (q b : Pair) (e : ℂ) (s : Set ℂ) (hs : s.Infinite)
    (h : ∀ x ∈ s, ∃ v : ℂ, v^2=(W c d k l).eval x ∧
      ev x v (stationary (W c d k l) (G d k l) q b e)=0) :
    stationary (W c d k l) (G d k l) q b e=0 :=
  physical_branch_zero c d k l hd hl _ s hs h
end FHTMS73
#print axioms FHTMS73.physical_branch_zero
#print axioms FHTMS73.physical_stationary_zero

namespace FHTMS74
open Filter Topology FHTMS37 FHTMS39

theorem single_branch_pole (c d k l w0 : ℂ) (hd : d ≠ 0) (hl : l ≠ 0)
    (hw : w0 ≠ 0) (hw2 : w0^2= -l)
    (q b : Pair) (e : ℂ) (s : Set ℂ) (hs : s.Infinite)
    (h : ∀ x ∈ s, ∃ v : ℂ, v^2=(W c d k l).eval x ∧
      ev x v (stationary (W c d k l) (G d k l) q b e)=0) :
    ∃ a u : ℂ → ℂ, AnalyticAt ℂ a 0 ∧ a 0=0 ∧ MeromorphicAt (fun z => 1/a z) 0 ∧
      (∀ᶠ z in 𝓝 (0:ℂ), a z≠0 →
        ∀ n, HasDerivAt (fun t => ev (1/a t) (-u t/(a t)^2) (jet (W c d k l) (G d k l) b n))
          (ev (1/a z) (-u z/(a z)^2) (jet (W c d k l) (G d k l) b (n+1))) z ∧
        ev (1/a z) (-u z/(a z)^2) (stationary (W c d k l) (G d k l) q b e)=0) :=
  FHTMS47.pole_differential c d k l w0 hw hw2 q b e
    (FHTMS73.physical_stationary_zero c d k l hd hl q b e s hs h)
end FHTMS74
#print axioms FHTMS74.single_branch_pole

namespace FHTMS75
open FHTMS55

-- Exact polynomial version of the normalized stationary recurrence.
theorem normalized_stationary (p : ℂ) (q b : Polynomial ℂ) :
    E (p+2) (E (p+1) (E p b)) -
      Polynomial.C 4 * q * E p b - Polynomial.C 2 * E 2 q * b =
    E (p+2) (E (p+1) (E p b)) -
      Polynomial.C 4 * E (p+2) (q*b) + Polynomial.C 2 * E 2 q * b := by
  have h := FHTMS71.shifted_product 2 p q b
  rw [add_comm (2 : ℂ) p] at h
  rw [h]
  have hc : Polynomial.C (4 : ℂ) = 2 * Polynomial.C (2 : ℂ) := by norm_num
  rw [hc]
  ring
end FHTMS75
#print axioms FHTMS75.normalized_stationary
