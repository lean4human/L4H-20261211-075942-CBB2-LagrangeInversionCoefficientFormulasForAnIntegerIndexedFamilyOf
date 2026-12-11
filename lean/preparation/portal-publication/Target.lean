import Mathlib

-- Integer power W^r of a power series W with W(0) = 1 (source: (1-t^2)^r for any
-- integer r; for r < 0 this is the |r|-th power of the formal reciprocal).
noncomputable def famZPow (W : PowerSeries ℚ) (r : ℤ) : PowerSeries ℚ :=
  if 0 ≤ r then W ^ r.toNat else (W⁻¹) ^ (-r).toNat

-- Source (Corollary 3): f_r(t) = t((1-t^2)^r - t), applied to a power series V
-- with V(0) = 0.
noncomputable def famF (r : ℤ) (V : PowerSeries ℚ) : PowerSeries ℚ :=
  V * (famZPow (1 - V ^ 2) r - V)

-- Corollary 3. For every integer r: the inverse U_r of f_r with U_r(0) = 0 exists;
-- for every such U_r with U_r = X * A (A = U_r/x):
--  (i) for n ≥ 0, s ≥ 1: [x^n] A^s = s/(n+s) * sum_{k=0}^{⌊n/2⌋}
--      binom(2n+s-2k-1, n-2k) (-1)^k binom(-r(2n+s-2k), k)  (generalized binomial);
--  (ii) for r ≥ 1: a_n = 1/(n+1) sum_{k=0}^{⌊n/2⌋} binom(2n-2k, n) binom(r(2n-2k+1)+k-1, k);
--  (iii) every a_n is an integer; (iv) a_n > 0 when r ≥ 0;
--  (v) A is algebraic over ℚ(x) (nonzero P ∈ ℚ[x][Y] with P(x, A) = 0) and
--      D-finite (nonzero homogeneous linear ODE with coefficients in ℚ[x]).
def wishpool_target_prop : Prop :=
  ∀ r : ℤ,
  (∃ U : PowerSeries ℚ, PowerSeries.coeff 0 U = 0 ∧ famF r U = PowerSeries.X) ∧
  ∀ U A : PowerSeries ℚ, PowerSeries.coeff 0 U = 0 → famF r U = PowerSeries.X →
    U = PowerSeries.X * A →
    (∀ n s : ℕ, 1 ≤ s →
      PowerSeries.coeff n (A ^ s) =
        (s : ℚ) / ((n : ℚ) + s) *
          ∑ k ∈ Finset.range (n / 2 + 1),
            ((Nat.choose (2 * n + s - 2 * k - 1) (n - 2 * k) : ℤ) * (-1) ^ k *
              Ring.choose (-r * ((2 * n + s - 2 * k : ℕ) : ℤ)) k : ℤ)) ∧
    (1 ≤ r → ∀ n : ℕ,
      PowerSeries.coeff n A =
        1 / ((n : ℚ) + 1) *
          ∑ k ∈ Finset.range (n / 2 + 1),
            ((Nat.choose (2 * n - 2 * k) n : ℤ) *
              Ring.choose (r * ((2 * n - 2 * k + 1 : ℕ) : ℤ) + (k : ℤ) - 1) k : ℤ)) ∧
    (∀ n : ℕ, ∃ z : ℤ, PowerSeries.coeff n A = (z : ℚ)) ∧
    (0 ≤ r → ∀ n : ℕ, 0 < PowerSeries.coeff n A) ∧
    (∃ P : Polynomial (Polynomial ℚ), P ≠ 0 ∧
      P.eval₂ (Polynomial.coeToPowerSeries.ringHom (R := ℚ)) A = 0) ∧
    (∃ d : ℕ, ∃ p : Fin (d + 1) → Polynomial ℚ, p ≠ 0 ∧
      ∑ i : Fin (d + 1), (p i : PowerSeries ℚ) *
        (fun F => PowerSeries.derivative (R := ℚ) F)^[(i : ℕ)] A = 0)
