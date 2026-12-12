import Target

open PowerSeries

-- The same binomial expansion works over the integers and the rationals.
noncomputable def cbbB (R : Type) [CommRing R] (r : ℤ) : PowerSeries R :=
  rescale (-1 : R) (binomialSeries R r)

lemma cbbB_coeff (R : Type) [CommRing R] (r : ℤ) (n : ℕ) :
    coeff n (cbbB R r) = ((-1 : R) ^ n) * ((Ring.choose r n : ℤ) : R) := by
  rw [cbbB, coeff_rescale, binomialSeries_coeff, zsmul_eq_mul, mul_one]

lemma cbbB_add (R : Type) [CommRing R] (r s : ℤ) :
    cbbB R (r + s) = cbbB R r * cbbB R s := by
  simp only [cbbB, binomialSeries_add, map_mul]

lemma cbbB_nat (R : Type) [CommRing R] (m : ℕ) :
    cbbB R m = (1 - X) ^ m := by
  rw [cbbB, binomialSeries_nat, map_pow, map_add, map_one, rescale_neg_one_X, sub_eq_add_neg]

lemma cbbB_mul (R : Type) [CommRing R] (r : ℤ) (m : ℕ) :
    cbbB R (r * m) = cbbB R r ^ m := by
  induction m with
  | zero => simp [cbbB, binomialSeries_zero]
  | succ m ih => rw [Nat.cast_succ, mul_add, mul_one, cbbB_add, ih, pow_succ]

noncomputable def cbbH (R : Type) [CommRing R] (r : ℤ) : PowerSeries R :=
  (cbbB R r).subst (X ^ 2 : PowerSeries R)

lemma cbbH_coeff (R : Type) [CommRing R] (r : ℤ) (n : ℕ) :
    coeff n (cbbH R r) =
      if 2 ∣ n then (-1 : R) ^ (n / 2) * ((Ring.choose r (n / 2) : ℤ) : R) else 0 := by
  rw [cbbH, coeff_subst_X_pow (by decide : 2 ≠ 0), cbbB_coeff]
  simp

@[simp] lemma cbbH_zero (R : Type) [CommRing R] (r : ℤ) :
    constantCoeff (cbbH R r) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, cbbH_coeff]
  simp

noncomputable def cbbF (R : Type) [CommRing R] (r : ℤ) : PowerSeries R :=
  X * (cbbH R r - X)

lemma cbbF_zero (R : Type) [CommRing R] (r : ℤ) :
    constantCoeff (cbbF R r) = 0 := by simp [cbbF]

lemma cbbF_unit (R : Type) [CommRing R] (r : ℤ) :
    IsUnit (coeff 1 (cbbF R r)) := by
  rw [cbbF, coeff_succ_X_mul 0, coeff_zero_eq_constantCoeff_apply]
  simp

lemma cbbB_cancel (R : Type) [CommRing R] (r : ℤ) :
    cbbB R r * cbbB R (-r) = 1 := by
  rw [← cbbB_add, add_neg_cancel]
  simpa using cbbB_nat R 0

lemma cbbH_cancel (r : ℤ) :
    cbbH ℚ r * cbbH ℚ (-r) = 1 := by
  rw [cbbH, cbbH, ← subst_mul (.X_pow (by decide : 2 ≠ 0)), cbbB_cancel,
    ← coe_substAlgHom (.X_pow (by decide : 2 ≠ 0)), map_one]

lemma cbbH_pow (r : ℤ) (m : ℕ) :
    cbbH ℚ (r * m) = cbbH ℚ r ^ m := by
  rw [cbbH, cbbB_mul, subst_pow (.X_pow (by decide : 2 ≠ 0))]
  rfl

lemma cbbH_subst_nat (U : PowerSeries ℚ) (h0 : constantCoeff U = 0) (m : ℕ) :
    (cbbH ℚ m).subst U = (1 - U ^ 2) ^ m := by
  have h := HasSubst.of_constantCoeff_zero' h0
  rw [cbbH, cbbB_nat, subst_comp_subst_apply (.X_pow (by decide : 2 ≠ 0)) h,
    subst_pow h, subst_X h]
  have h2 := HasSubst.of_constantCoeff_zero' (show constantCoeff (U ^ 2) = 0 by simp [h0])
  rw [← coe_substAlgHom h2, map_pow, map_sub, map_one, substAlgHom_X]

lemma cbbH_subst (U : PowerSeries ℚ) (h0 : constantCoeff U = 0) (r : ℤ) :
    (cbbH ℚ r).subst U = famZPow (1 - U ^ 2) r := by
  have h := HasSubst.of_constantCoeff_zero' h0
  unfold famZPow
  split_ifs with hr
  · conv => lhs; rw [← Int.toNat_of_nonneg hr]
    exact cbbH_subst_nat U h0 _
  · have eq := congrArg (subst (R := ℚ) U) (cbbH_cancel r)
    have ho : (1 : PowerSeries ℚ).subst U = 1 := by rw [← coe_substAlgHom h, map_one]
    rw [subst_mul h, ho] at eq
    have hn : (cbbH ℚ (-r)).subst U = (1 - U ^ 2) ^ (-r).toNat := by
      simpa only [Int.toNat_of_nonneg (show 0 ≤ -r by omega)] using
        cbbH_subst_nat U h0 (-r).toNat
    rw [hn] at eq
    have hi : (1 - U ^ 2) ^ (-r).toNat * ((1 - U ^ 2)⁻¹) ^ (-r).toNat = 1 := by
      rw [← mul_pow, PowerSeries.mul_inv_cancel _ (by simp [h0]), one_pow]
    exact left_inv_eq_right_inv eq hi

lemma cbbF_subst (r : ℤ) (U : PowerSeries ℚ) (h0 : constantCoeff U = 0) :
    (cbbF ℚ r).subst U = famF r U := by
  have h := HasSubst.of_constantCoeff_zero' h0
  rw [cbbF, subst_mul h, subst_sub h, subst_X h, cbbH_subst U h0]
  rfl

lemma cbbIntegerInverse (r : ℤ) :
    ∃ V : PowerSeries ℤ, constantCoeff (V.map (Int.castRingHom ℚ)) = 0 ∧
      (cbbF ℚ r).subst (V.map (Int.castRingHom ℚ)) = X := by
  let V := (cbbF ℤ r).substInvOfIsUnit (cbbF_unit ℤ r)
  have h0 : constantCoeff V = 0 := constantCoeff_substInvOfIsUnit _ _
  have he : (cbbF ℤ r).subst V = X :=
    subst_substInvOfIsUnit_right _ (cbbF_zero ℤ r) _
  let i := Int.castRingHom ℚ
  have hm : (cbbH ℤ r).map i = cbbH ℚ r := by
    ext n
    by_cases hn : 2 ∣ n <;> simp [coeff_map, cbbH_coeff, i, hn]
  have hf : (cbbF ℤ r).map i = cbbF ℚ r := by
    rw [cbbF, map_mul, map_sub, map_X, hm, cbbF]
  refine ⟨V, ?_, ?_⟩
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, h0,
      map_zero]
  · have hs : PowerSeries.map i ((cbbF ℤ r).subst V) = ((cbbF ℤ r).map i).subst (V.map i) :=
      map_subst (HasSubst.of_constantCoeff_zero' h0) _
    rw [hf, he, map_X] at hs
    exact hs.symm

lemma cbbExist (r : ℤ) :
    ∃ U : PowerSeries ℚ, coeff 0 U = 0 ∧ famF r U = X := by
  obtain ⟨V, h0, he⟩ := cbbIntegerInverse r
  rw [cbbF_subst r _ h0] at he
  exact ⟨_, (coeff_zero_eq_constantCoeff_apply _).trans h0, he⟩

lemma cbbIntegral (r : ℤ) (U A : PowerSeries ℚ) (h0 : constantCoeff U = 0)
    (he : (cbbF ℚ r).subst U = X) (hu : U = X * A) (n : ℕ) :
    ∃ z : ℤ, coeff n A = (z : ℚ) := by
  obtain ⟨V, hv, hv'⟩ := cbbIntegerInverse r
  have e := (eq_substInvOfIsUnit_of_subst_eq_X _ (cbbF_zero ℚ r) (cbbF_unit ℚ r)
    (.of_constantCoeff_zero' h0) he).trans (eq_substInvOfIsUnit_of_subst_eq_X _
      (cbbF_zero ℚ r) (cbbF_unit ℚ r) (.of_constantCoeff_zero' hv) hv').symm
  refine ⟨coeff (n + 1) V, ?_⟩
  rw [← coeff_succ_X_mul, ← hu, e, coeff_map]
  rfl

-- For U G = X the degree-zero term of the substituted series contributes
-- nothing at a positive index. This is the derivative cancellation.
lemma cbbVanishing (U G : PowerSeries ℚ) (he : U * G = X) (n : ℕ) :
    coeff (n + 1) (derivative U * G ^ (n + 1 + 1)) = 0 := by
  have hd := congrArg (derivative (R := ℚ)) he
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, derivative_X] at hd
  have h : derivative U * G ^ (n + 1 + 1) =
      G ^ (n + 1) - X * (G ^ n * derivative G) := by
    rw [← he, pow_succ, pow_succ]
    linear_combination G ^ n * G * hd
  rw [h, map_sub, coeff_succ_X_mul, sub_eq_zero]
  have hd' := coeff_derivative (G ^ (n + 1)) n
  rw [derivative_pow, mul_assoc, coeff_natCast_mul, Nat.add_sub_cancel, Nat.cast_succ] at hd'
  apply mul_left_cancel₀ (show (n : ℚ) + 1 ≠ 0 by positivity)
  rw [hd', mul_comm]

lemma cbbChange (U G : PowerSeries ℚ) (h0 : constantCoeff U = 0)
    (he : U * G = X) (B : PowerSeries ℚ) (n : ℕ) :
    coeff n (B.subst U * (derivative U * G ^ (n + 1))) = coeff n B := by
  have hs := HasSubst.of_constantCoeff_zero' h0
  induction n generalizing B with
  | zero =>
    have hd := congrArg (derivative (R := ℚ)) he
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, derivative_X] at hd
    have hdc := congrArg (constantCoeff (R := ℚ)) hd
    simp only [map_add, map_mul, h0, zero_mul, zero_add, map_one] at hdc
    rw [pow_one, mul_comm (derivative U), coeff_zero_eq_constantCoeff_apply,
      map_mul, map_mul, hdc, mul_one,
      coeff_zero_eq_constantCoeff_apply]
    exact constantCoeff_subst_of_constantCoeff_zero h0 B
  | succ n ih =>
    let T : PowerSeries ℚ := mk fun p => coeff (p + 1) B
    have hb : B = X * T + C (constantCoeff B) := eq_X_mul_shift_add_const B
    have hc : (C (constantCoeff B)).subst U = C (constantCoeff B) := subst_C _
    have ht : (U * T.subst U) * (derivative U * G ^ (n + 1 + 1)) =
        X * (T.subst U * (derivative U * G ^ (n + 1))) := by
      rw [← he, pow_succ]
      ring
    conv => lhs; rw [hb, subst_add hs, subst_mul hs, subst_X hs, hc, add_mul,
      ht, map_add, coeff_succ_X_mul, coeff_C_mul, cbbVanishing U G he, mul_zero, add_zero]
    rw [ih]
    exact coeff_mk _ _

lemma cbbLagrange (U A G P : PowerSeries ℚ) (h0 : constantCoeff U = 0)
    (hu : U = X * A) (he : U * G = X) (hp : P.subst U * G = 1) (n s : ℕ) :
    coeff n (A ^ (s + 1)) =
      ((s : ℚ) + 1) / ((n : ℚ) + (s + 1)) * coeff n (P ^ (n + (s + 1))) := by
  have hs := HasSubst.of_constantCoeff_zero' h0
  have h := cbbChange U G h0 he (P ^ (n + (s + 1)) * X ^ s) (n + s)
  rw [coeff_mul_X_pow, subst_mul hs, subst_pow hs, subst_pow hs, subst_X hs,
    ← Nat.add_assoc] at h
  have h1 : P.subst U ^ (n + s + 1) * U ^ s * (derivative U * G ^ (n + s + 1)) =
      U ^ s * derivative U := by
    calc
      _ = (P.subst U * G) ^ (n + s + 1) * (U ^ s * derivative U) := by rw [mul_pow]; ring
      _ = _ := by rw [hp, one_pow, one_mul]
  rw [h1] at h
  have hd := coeff_derivative (U ^ (s + 1)) (n + s)
  rw [derivative_pow, Nat.add_sub_cancel, mul_assoc, coeff_natCast_mul, h,
    Nat.add_assoc n s 1, hu, mul_pow, mul_comm (X ^ (s + 1)), coeff_mul_X_pow] at hd
  push_cast at hd
  rw [div_mul_eq_mul_div, eq_div_iff (by positivity), ← add_assoc]
  exact hd.symm

lemma cbbExpand (B H D : PowerSeries ℚ) (n : ℕ) :
    coeff n (B.subst (X * H) * D) =
      ∑ j ∈ Finset.range (n + 1), coeff j B * coeff (n - j) (H ^ j * D) := by
  have hz : constantCoeff (X * H) = 0 := by simp
  have hs := HasSubst.of_constantCoeff_zero' hz
  induction n generalizing B D with
  | zero =>
    have hc : constantCoeff (B.subst (X * H)) = constantCoeff B :=
      constantCoeff_subst_of_constantCoeff_zero hz B
    simp [coeff_zero_eq_constantCoeff_apply, hc]
  | succ n ih =>
    let T : PowerSeries ℚ := mk fun p => coeff (p + 1) B
    have hb : B = X * T + C (constantCoeff B) := eq_X_mul_shift_add_const B
    have hc : (C (constantCoeff B)).subst (X * H) = C (constantCoeff B) := subst_C _
    have ht : X * H * T.subst (X * H) * D = X * (T.subst (X * H) * (H * D)) := by ring
    conv => lhs; rw [hb, subst_add hs, subst_mul hs, subst_X hs, hc, add_mul, ht,
      map_add, coeff_succ_X_mul, coeff_C_mul, ih]
    conv => rhs; rw [Finset.sum_range_succ']
    simp only [Nat.sub_zero, coeff_zero_eq_constantCoeff_apply, pow_zero, one_mul, T, coeff_mk,
      Nat.succ_sub_succ_eq_sub, pow_succ, mul_assoc]

lemma cbbSign (z : ℤ) (k : ℕ) :
    (-1 : ℤ) ^ k * Ring.choose (-z) k = Ring.choose (z + k - 1) k := by
  have hu : ((k : ℤ).negOnePow : ℤ) = (-1 : ℤ) ^ k := by
    simpa only [Int.cast_id] using Int.cast_negOnePow_natCast ℤ k
  rw [Ring.choose_neg, Units.smul_def, smul_eq_mul, hu, ← mul_assoc,
    ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

lemma cbbNeg (m j : ℕ) (hm : 0 < m) :
    coeff j (cbbB ℚ (-(m : ℤ))) = (Nat.choose (m + j - 1) j : ℚ) := by
  rw [cbbB_coeff]
  have h := cbbSign (m : ℤ) j
  rw [show (m : ℤ) + j - 1 = ((m + j - 1 : ℕ) : ℤ) by omega, Ring.choose_natCast] at h
  exact_mod_cast h

noncomputable def cbbPhi (r : ℤ) : PowerSeries ℚ := (cbbH ℚ r - X)⁻¹

lemma cbbPhi_cancel (r : ℤ) : (cbbH ℚ r - X) * cbbPhi r = 1 :=
  PowerSeries.mul_inv_cancel _ (by simp)

lemma cbbPhi_pow (r : ℤ) (m : ℕ) :
    cbbPhi r ^ m = (cbbB ℚ (-(m : ℤ))).subst (X * cbbH ℚ (-r)) * cbbH ℚ (-r) ^ m := by
  let H := cbbH ℚ (-r)
  have hs := HasSubst.of_constantCoeff_zero' (show constantCoeff (X * H) = 0 by simp)
  have h := congrArg (subst (R := ℚ) (X * H)) (cbbB_cancel ℚ m)
  rw [cbbB_nat, ← coe_substAlgHom hs, map_mul, map_pow, map_sub, map_one,
    substAlgHom_X, coe_substAlgHom] at h
  have hf : (cbbH ℚ r - X) * H = 1 - X * H := by
    rw [sub_mul, cbbH_cancel]
  have hi : cbbPhi r ^ m * (cbbH ℚ r - X) ^ m = 1 := by
    rw [← mul_pow, mul_comm, cbbPhi_cancel, one_pow]
  apply left_inv_eq_right_inv hi
  · rw [mul_left_comm, ← mul_pow, hf, mul_comm]
    exact h

lemma cbbSum (r : ℤ) (n s : ℕ) (hs : 1 ≤ s) :
    coeff n (cbbPhi r ^ (n + s)) =
      ∑ k ∈ Finset.range (n / 2 + 1),
        (((Nat.choose (2 * n + s - 2 * k - 1) (n - 2 * k) : ℤ) * (-1) ^ k *
          Ring.choose (-r * ((2 * n + s - 2 * k : ℕ) : ℤ)) k : ℤ) : ℚ) := by
  rw [cbbPhi_pow, cbbExpand]
  simp_rw [← pow_add, ← cbbH_pow]
  symm
  apply Finset.sum_of_injOn (fun k => n - 2 * k)
  · intro i hi j hj hij
    simp only [Finset.mem_coe, Finset.mem_range] at hi hj
    change n - 2 * i = n - 2 * j at hij
    omega
  · intro i hi
    simp only [Finset.mem_coe, Finset.mem_range]
    omega
  · intro j hj h
    rw [Finset.mem_range] at hj
    have ho : ¬ 2 ∣ (n - j) := by
      intro hd
      apply h
      refine ⟨(n - j) / 2, ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_range]
        omega
      · change n - 2 * ((n - j) / 2) = j
        omega
    rw [cbbH_coeff, ite_eq_right ho, mul_zero]
  · intro k hk
    rw [Finset.mem_range] at hk
    rw [cbbNeg _ _ (by omega), cbbH_coeff, show n - (n - 2 * k) = 2 * k by omega,
      ite_eq_left (dvd_mul_right _ _), Nat.mul_div_cancel_left _ (by decide : 0 < 2),
      show n + s + (n - 2 * k) - 1 = 2 * n + s - 2 * k - 1 by omega,
      show n - 2 * k + (n + s) = 2 * n + s - 2 * k by omega]
    rw [Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_pow, Int.cast_neg, Int.cast_one,
      mul_assoc]

lemma cbbPowers (r : ℤ) (U A : PowerSeries ℚ) (h0 : constantCoeff U = 0)
    (he : (cbbF ℚ r).subst U = X) (hu : U = X * A) (n s : ℕ) (hs : 1 ≤ s) :
    coeff n (A ^ s) =
      (s : ℚ) / ((n : ℚ) + s) *
        ∑ k ∈ Finset.range (n / 2 + 1),
          ((Nat.choose (2 * n + s - 2 * k - 1) (n - 2 * k) : ℤ) * (-1) ^ k *
            Ring.choose (-r * ((2 * n + s - 2 * k : ℕ) : ℤ)) k : ℤ) := by
  have h := HasSubst.of_constantCoeff_zero' h0
  rw [cbbF, subst_mul h, subst_X h] at he
  have hp : (cbbPhi r).subst U * (cbbH ℚ r - X).subst U = 1 := by
    rw [mul_comm, ← subst_mul h, cbbPhi_cancel, ← coe_substAlgHom h, map_one]
  obtain _ | s := s
  · omega
  rw [cbbLagrange U _ _ _ h0 hu he hp, cbbSum r n _ hs, Nat.cast_succ]
  norm_cast

lemma cbbSingle (r : ℤ) (U A : PowerSeries ℚ) (h0 : constantCoeff U = 0)
    (he : (cbbF ℚ r).subst U = X) (hu : U = X * A) (n : ℕ) :
    coeff n A = 1 / ((n : ℚ) + 1) *
      ∑ k ∈ Finset.range (n / 2 + 1),
        ((Nat.choose (2 * n - 2 * k) n : ℤ) *
          Ring.choose (r * ((2 * n - 2 * k + 1 : ℕ) : ℤ) + (k : ℤ) - 1) k : ℤ) := by
  have h := cbbPowers r U A h0 he hu n 1 le_rfl
  rw [pow_one, Nat.cast_one] at h
  rw [h]
  congr 1
  apply congrArg (fun z : ℤ => (z : ℚ))
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  have hc : Nat.choose (2 * n - 2 * k) (n - 2 * k) = Nat.choose (2 * n - 2 * k) n := by
    simpa only [show 2 * n - 2 * k - n = n - 2 * k by omega] using
      (Nat.choose_symm (n := 2 * n - 2 * k) (k := n) (by omega))
  rw [show 2 * n + 1 - 2 * k - 1 = 2 * n - 2 * k by omega, hc,
    show 2 * n + 1 - 2 * k = 2 * n - 2 * k + 1 by omega, mul_assoc, neg_mul, cbbSign]

lemma cbbChooseNonneg (z : ℤ) (k : ℕ) (hz : 0 ≤ z) :
    0 ≤ Ring.choose (z + (k : ℤ) - 1) k := by
  cases k with
  | zero => simp
  | succ k =>
    have h : 0 ≤ z + (↑(k + 1) : ℤ) - 1 := by omega
    rw [← Int.toNat_of_nonneg h, Ring.choose_natCast]
    positivity

lemma cbbPositive (r : ℤ) (U A : PowerSeries ℚ) (h0 : constantCoeff U = 0)
    (he : (cbbF ℚ r).subst U = X) (hu : U = X * A) (hr : 0 ≤ r) (n : ℕ) :
    0 < coeff n A := by
  rw [cbbSingle r U A h0 he hu n]
  apply mul_pos (by positivity)
  apply Int.cast_pos.mpr
  apply Finset.sum_pos'
  · intro k _
    exact mul_nonneg (by positivity) (cbbChooseNonneg _ _ (by positivity))
  · refine ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
    simp only [mul_zero, Nat.sub_zero, Ring.choose_zero_right, mul_one]
    exact_mod_cast Nat.choose_pos (show n ≤ 2 * n by omega)

-- Clear the reciprocal, keeping both exponents natural.
lemma cbbRelation (r : ℤ) (U : PowerSeries ℚ)
    (h0 : constantCoeff U = 0) (he : famF r U = X) :
    U * (1 - U ^ 2) ^ r.toNat = (X + U ^ 2) * (1 - U ^ 2) ^ (-r).toNat := by
  unfold famF famZPow at he
  rw [mul_sub, ← pow_two, sub_eq_iff_eq_add] at he
  split_ifs at he with hr
  · rw [Int.toNat_eq_zero.mpr (by omega : -r ≤ 0), pow_zero, mul_one, he]
  · rw [Int.toNat_eq_zero.mpr (by omega : r ≤ 0), pow_zero, ← he, mul_assoc, ← mul_pow,
      PowerSeries.inv_mul_cancel _ (by simp [h0]), one_pow]

lemma cbbAlgebraic (U : PowerSeries ℚ) (a b : ℕ)
    (he : U * (1 - U ^ 2) ^ a = (X + U ^ 2) * (1 - U ^ 2) ^ b) :
    IsAlgebraic (Polynomial ℚ) U := by
  let P : Polynomial (Polynomial ℚ) :=
    Polynomial.X * (1 - Polynomial.X ^ 2) ^ a -
      (Polynomial.C Polynomial.X + Polynomial.X ^ 2) * (1 - Polynomial.X ^ 2) ^ b
  have hn : P ≠ 0 := by
    intro h
    have e := congrArg (Polynomial.eval (0 : Polynomial ℚ)) h
    simp [P] at e
  refine ⟨P, hn, ?_⟩
  have hx : algebraMap (Polynomial ℚ) (PowerSeries ℚ) Polynomial.X = X := Polynomial.coe_X
  simp only [P, map_sub, map_mul, map_pow, map_one, Polynomial.aeval_X, map_add,
    Polynomial.aeval_C, hx, sub_eq_zero]
  exact he

lemma cbbAlgebraicA (U A : PowerSeries ℚ) (hu : U = X * A)
    (ha : IsAlgebraic (Polynomial ℚ) U) :
    ∃ P : Polynomial (Polynomial ℚ), P ≠ 0 ∧
      P.eval₂ (Polynomial.coeToPowerSeries.ringHom (R := ℚ)) A = 0 := by
  have hx : algebraMap (Polynomial ℚ) (PowerSeries ℚ) Polynomial.X = X := Polynomial.coe_X
  have h : IsAlgebraic (Polynomial ℚ) ((Polynomial.X : Polynomial ℚ) • A) := by
    rw [Algebra.smul_def, hx, ← hu]
    exact ha
  exact IsAlgebraic.of_smul (mem_nonZeroDivisors_of_ne_zero Polynomial.X_ne_zero) h

-- Division closure descends to the series whose first derivative is in S.
def CbbClosed (S : Subring (PowerSeries ℚ)) : Prop :=
  ∀ {x y : PowerSeries ℚ}, x ≠ 0 → x ∈ S → x * y ∈ S → y ∈ S

def cbbStep (S : Subring (PowerSeries ℚ)) : Subring (PowerSeries ℚ) where
  carrier := {x | x ∈ S ∧ derivative x ∈ S}
  zero_mem' := ⟨S.zero_mem, by rw [map_zero]; exact S.zero_mem⟩
  one_mem' := ⟨S.one_mem, by rw [derivative_one]; exact S.zero_mem⟩
  add_mem' := by
    intro x y hx hy
    exact ⟨S.add_mem hx.1 hy.1, by rw [map_add]; exact S.add_mem hx.2 hy.2⟩
  neg_mem' := by
    intro x hx
    exact ⟨S.neg_mem hx.1, by rw [map_neg]; exact S.neg_mem hx.2⟩
  mul_mem' := by
    intro x y hx hy
    refine ⟨S.mul_mem hx.1 hy.1, ?_⟩
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact S.add_mem (S.mul_mem hx.1 hy.2) (S.mul_mem hy.1 hx.2)

lemma cbbStep_closed (S : Subring (PowerSeries ℚ)) (hs : CbbClosed S) :
    CbbClosed (cbbStep S) := by
  intro x y hx h1 h2
  have hy := hs hx h1.1 h2.1
  refine ⟨hy, hs hx h1.1 ?_⟩
  have h : derivative (x * y) ∈ S := h2.2
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h
  simpa only [add_sub_cancel_right] using S.sub_mem h (S.mul_mem hy h1.2)

lemma cbbDiffPow (U : PowerSeries ℚ) (a : ℕ) :
    derivative ((1 - U ^ 2) ^ a) =
    -((a : PowerSeries ℚ) * (1 - U ^ 2) ^ (a - 1) * (U + U)) * derivative U := by
  rw [derivative_pow, map_sub, derivative_one, derivative_pow U, pow_one]
  push_cast
  ring

lemma cbbDiffRelation (U : PowerSeries ℚ) (a b : ℕ)
    (he : U * (1 - U ^ 2) ^ a = (X + U ^ 2) * (1 - U ^ 2) ^ b) :
    let W := 1 - U ^ 2
    let L := fun m : ℕ => -((m : PowerSeries ℚ) * W ^ (m - 1) * (U + U))
    (U * L a + W ^ a - ((X + U ^ 2) * L b + W ^ b * (U + U))) * derivative U = W ^ b := by
  have hd := congrArg (derivative (R := ℚ)) he
  rw [Derivation.leibniz, Derivation.leibniz, cbbDiffPow, cbbDiffPow, map_add,
    derivative_X, pow_two U, Derivation.leibniz] at hd
  simp only [smul_eq_mul, ← pow_two] at hd
  dsimp only
  linear_combination hd

lemma cbbDiffMem (S : Subring (PowerSeries ℚ)) (hs : CbbClosed S)
    (U : PowerSeries ℚ) (hx : X ∈ S) (hu : U ∈ S) (h0 : constantCoeff U = 0) (a b : ℕ)
    (he : U * (1 - U ^ 2) ^ a = (X + U ^ 2) * (1 - U ^ 2) ^ b) :
    derivative U ∈ S := by
  let W := 1 - U ^ 2
  let L := fun m : ℕ => -((m : PowerSeries ℚ) * W ^ (m - 1) * (U + U))
  have hw : W ∈ S := S.sub_mem S.one_mem (S.pow_mem hu 2)
  have hl (m : ℕ) : L m ∈ S := S.neg_mem (S.mul_mem
    (S.mul_mem (natCast_mem S m) (S.pow_mem hw _)) (S.add_mem hu hu))
  have h := cbbDiffRelation U a b he
  let v := U * L a + W ^ a - ((X + U ^ 2) * L b + W ^ b * (U + U))
  have hv : v ∈ S := S.sub_mem (S.add_mem (S.mul_mem hu (hl a)) (S.pow_mem hw a))
    (S.add_mem (S.mul_mem (S.add_mem hx (S.pow_mem hu 2)) (hl b))
      (S.mul_mem (S.pow_mem hw b) (S.add_mem hu hu)))
  change v * derivative U = W ^ b at h
  have hn : v ≠ 0 := by
    intro e
    have hc := congrArg (constantCoeff (R := ℚ)) h
    simp [e, W, h0] at hc
  exact hs hn hv (h.symm ▸ S.pow_mem hw b : v * derivative U ∈ S)

lemma cbbAllDiff (U A : PowerSeries ℚ) (h0 : constantCoeff U = 0)
    (hu : U = X * A) (a b : ℕ)
    (he : U * (1 - U ^ 2) ^ a = (X + U ^ 2) * (1 - U ^ 2) ^ b)
    (n : ℕ) (S : Subring (PowerSeries ℚ)) (hs : CbbClosed S) (hx : X ∈ S) (hU : U ∈ S) :
    (fun F => derivative (R := ℚ) F)^[n] A ∈ S := by
  induction n generalizing S with
  | zero => exact hs X_ne_zero hx (hu ▸ hU)
  | succ n ih =>
    have hx' : X ∈ cbbStep S := ⟨hx, by rw [derivative_X]; exact S.one_mem⟩
    have hU' : U ∈ cbbStep S := ⟨hU, cbbDiffMem S hs U hx hU h0 a b he⟩
    rw [Function.iterate_succ_apply']
    exact (ih (cbbStep S) (cbbStep_closed S hs) hx' hU').2

lemma cbbClosedField {E : Type} [Field E] (j : PowerSeries ℚ →+* E)
    (hj : Function.Injective j) (L : Subfield E) :
    CbbClosed (L.toSubring.comap j) := by
  intro x y hx h1 h2
  change j x ∈ L at h1
  change j (x * y) ∈ L at h2
  change j y ∈ L
  have hne : j x ≠ 0 := fun e => hx (hj (e.trans (map_zero j).symm))
  rw [map_mul, mul_comm] at h2
  simpa only [mul_div_cancel_right₀ _ hne] using L.div_mem h2 h1

-- Linear independence over the polynomial ring would persist on
-- passing to its fraction field, contradicting the dimension bound.
lemma cbbDepend {R K B E : Type} [CommRing R] [IsDomain R] [Field K] [CommRing B] [Field E]
    [Algebra R K] [IsFractionRing R K] [Algebra R B] [Algebra R E]
    [Algebra K E] [IsScalarTower R K E] (j : B →ₐ[R] E) (hj : Function.Injective j)
    (L : IntermediateField K E) [FiniteDimensional K L]
    (v : ℕ → B) (hv : ∀ i, j (v i) ∈ L) :
    ∃ d : ℕ, ∃ p : Fin (d + 1) → R, p ≠ 0 ∧
      ∑ i : Fin (d + 1), p i • v i = 0 := by
  let d := Module.finrank K L
  let w : Fin (d + 1) → B := fun i => v i
  have hn : ¬ LinearIndependent R w := by
    intro h
    have hj' : Function.Injective j.toLinearMap := hj
    have hi := (h.map' j.toLinearMap (LinearMap.ker_eq_bot.mpr hj')).localization K
      (nonZeroDivisors R)
    let u : Fin (d + 1) → L := fun i => ⟨j (v i), hv i⟩
    have hl : LinearIndependent K u := LinearIndependent.of_comp L.val.toLinearMap hi
    have hc := hl.fintype_card_le_finrank
    rw [Fintype.card_fin] at hc
    exact (Nat.not_succ_le_self d) hc
  obtain ⟨p, hp, i, hi⟩ := Fintype.not_linearIndependent_iff.mp hn
  refine ⟨d, p, ?_, hp⟩
  intro h
  exact hi (by rw [h]; rfl)

lemma cbbFieldDepend {R K B E : Type} [CommRing R] [IsDomain R] [Field K]
    [CommRing B] [Field E] [Algebra R K] [IsFractionRing R K] [Algebra R B]
    [Algebra R E] [Algebra K E] [IsScalarTower R K E] (j : B →ₐ[R] E)
    (hj : Function.Injective j) (u : B) (ha : IsAlgebraic R u) (v : ℕ → B)
    (hv : ∀ L : Subfield E, (∀ x : R, algebraMap R E x ∈ L) → j u ∈ L →
      ∀ i, j (v i) ∈ L) :
    ∃ d : ℕ, ∃ p : Fin (d + 1) → R, p ≠ 0 ∧
      ∑ i : Fin (d + 1), p i • v i = 0 := by
  have h : IsAlgebraic K (j u) :=
    (ha.algHom j).extendScalars (IsFractionRing.injective R K)
  let L := IntermediateField.adjoin K ({j u} : Set E)
  let _ : FiniteDimensional K L := IntermediateField.adjoin.finiteDimensional h.isIntegral
  apply cbbDepend j hj L v
  apply hv L.toSubfield _ (IntermediateField.mem_adjoin_simple_self K (j u))
  intro x
  rw [IsScalarTower.algebraMap_apply R K E]
  exact L.algebraMap_mem _

lemma cbbFractionDepend {R B : Type} [CommRing R] [IsDomain R] [CommRing B]
    [IsDomain B] [Algebra R B] (hi : Function.Injective (algebraMap R B))
    (u : B) (ha : IsAlgebraic R u) (v : ℕ → B)
    (hv : ∀ L : Subfield (FractionRing B),
      (∀ x : R, algebraMap B (FractionRing B) (algebraMap R B x) ∈ L) →
      algebraMap B (FractionRing B) u ∈ L →
      ∀ i, algebraMap B (FractionRing B) (v i) ∈ L) :
    ∃ d : ℕ, ∃ p : Fin (d + 1) → R, p ≠ 0 ∧
      ∑ i : Fin (d + 1), p i • v i = 0 := by
  let g := (algebraMap B (FractionRing B)).comp (algebraMap R B)
  have hg : Function.Injective g := (IsFractionRing.injective B (FractionRing B)).comp hi
  let _ : Algebra R (FractionRing B) := g.toAlgebra
  let j : B →ₐ[R] (FractionRing B) :=
    { algebraMap B (FractionRing B) with commutes' := fun _ => rfl }
  let _ : Algebra (FractionRing R) (FractionRing B) :=
    (IsFractionRing.lift (K := FractionRing R) hg).toAlgebra
  let _ := IsScalarTower.of_algebraMap_eq (R := R) (S := FractionRing R) (A := FractionRing B)
    fun x => (IsFractionRing.lift_algebraMap (K := FractionRing R) hg x).symm
  exact cbbFieldDepend (K := FractionRing R) j
    (IsFractionRing.injective B (FractionRing B)) u ha v hv

lemma cbbDFinite (U A : PowerSeries ℚ) (h0 : constantCoeff U = 0)
    (hu : U = X * A) (a b : ℕ)
    (he : U * (1 - U ^ 2) ^ a = (X + U ^ 2) * (1 - U ^ 2) ^ b)
    (ha : IsAlgebraic (Polynomial ℚ) U) :
    ∃ d : ℕ, ∃ p : Fin (d + 1) → Polynomial ℚ, p ≠ 0 ∧
      ∑ i : Fin (d + 1), (p i : PowerSeries ℚ) *
        (fun F => PowerSeries.derivative (R := ℚ) F)^[(i : ℕ)] A = 0 := by
  let v := fun n : ℕ => (fun F => derivative (R := ℚ) F)^[n] A
  have hi : Function.Injective (algebraMap (Polynomial ℚ) (PowerSeries ℚ)) :=
    Polynomial.coe_injective ℚ
  suffices ∃ d : ℕ, ∃ p : Fin (d + 1) → Polynomial ℚ, p ≠ 0 ∧
      ∑ i : Fin (d + 1), p i • v i = 0 by
    have hcoe (p : Polynomial ℚ) :
        algebraMap (Polynomial ℚ) (PowerSeries ℚ) p = (p : PowerSeries ℚ) := rfl
    simpa only [Algebra.smul_def, hcoe, v] using this
  apply cbbFractionDepend hi U ha v
  intro L hx hU n
  have hX := hx Polynomial.X
  rw [show algebraMap (Polynomial ℚ) (PowerSeries ℚ) Polynomial.X = X from Polynomial.coe_X] at hX
  exact cbbAllDiff U A h0 hu a b he n _
    (cbbClosedField _ (IsFractionRing.injective (PowerSeries ℚ) _) L) hX hU

theorem wishpool_solution : wishpool_target_prop := by
  intro r
  refine ⟨cbbExist r, ?_⟩
  intro U A h0 hf hu
  rw [coeff_zero_eq_constantCoeff_apply] at h0
  have he := (cbbF_subst r U h0).trans hf
  have hrel := cbbRelation r U h0 hf
  have ha := cbbAlgebraic U _ _ hrel
  exact ⟨cbbPowers r U A h0 he hu, fun _ => cbbSingle r U A h0 he hu,
    cbbIntegral r U A h0 he hu, cbbPositive r U A h0 he hu, cbbAlgebraicA U A hu ha,
    cbbDFinite U A h0 hu _ _ hrel ha⟩
