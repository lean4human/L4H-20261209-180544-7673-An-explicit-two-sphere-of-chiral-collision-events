import Target

/-!
Every `Λ ∈ SO⁺(1,3)` preserves the Minkowski product, and so does parity. Hence a symmetry with
`Λ e_{σ i} = 𝒫 e_i` for all slots forces `mdot (e (σ i)) (e (σ j)) = mdot (e i) (e j)`.

* If `σ` exchanges `p` and `q`, the masses `p·p = 899` and `q·q = 399` would agree.
* If `σ` fixes `p, q` and exchanges `a, b`, the products with `p`, with `q` and the masses of
  `a, b` give `s = d = t = 0`, which is not on the unit sphere.
* If `σ` is the identity, then `Λ` and the parity matrix `η` agree on all four events, so
  `det Λ · det E = det η · det E` for the event matrix `E`. As `det Λ = 1` and `det η = -1`,
  `det E = 0`; but the events are linearly independent because `√(4+t), √(4-t) > 0`.
-/

open Matrix

theorem ChiralFamilyProof.mdot_eq (x y : Fin 4 → ℝ) : mdot x y = x ⬝ᵥ (eta *ᵥ y) := by
  simp only [mdot, eta, dotProduct, Fin.sum_univ_four, Matrix.mulVec_diagonal,
    Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

theorem ChiralFamilyProof.mdot_lorentz {Λ : Matrix (Fin 4) (Fin 4) ℝ} (h : Λᵀ * eta * Λ = eta)
    (x y : Fin 4 → ℝ) : mdot (Λ *ᵥ x) (Λ *ᵥ y) = mdot x y := by
  rw [mdot_eq, mdot_eq, Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    show Λ *ᵥ x = x ᵥ* Λᵀ by rw [Matrix.vecMul_transpose],
    Matrix.vecMul_vecMul, ← Matrix.mul_assoc, h, Matrix.dotProduct_mulVec]

theorem ChiralFamilyProof.mdot_parity (x y : Fin 4 → ℝ) : mdot (parity x) (parity y) = mdot x y := by
  simp [mdot, parity]

theorem ChiralFamilyProof.parity_eq (x : Fin 4 → ℝ) : parity x = eta *ᵥ x := by
  ext μ
  fin_cases μ <;> simp [parity, eta, Matrix.mulVec_diagonal]

theorem ChiralFamilyProof.det_eta : eta.det = -1 := by
  norm_num [eta, Matrix.det_diagonal, Fin.prod_univ_four]

open ChiralFamilyProof in
theorem wishpool_solution : wishpool_target_prop := by
  intro s t d hsph Λ hΛ σ hσ heq
  obtain ⟨hL, hdet, -⟩ := hΛ
  have hσv : ∀ i : Fin 4, ((σ i : ℕ) < 2 ↔ (i : ℕ) < 2) := hσ
  have ht2 : t ^ 2 ≤ 1 := by nlinarith [sq_nonneg s, sq_nonneg d]
  have htA : 0 < 4 + t := by nlinarith
  have htB : 0 < 4 - t := by nlinarith
  have hAA := Real.mul_self_sqrt htA.le
  have hBB := Real.mul_self_sqrt htB.le
  have hrow : ∀ i, Λ *ᵥ family s t d (σ i) = parity (family s t d i) :=
    fun i => congrFun heq i
  have hG : ∀ i j, mdot (family s t d (σ i)) (family s t d (σ j)) =
      mdot (family s t d i) (family s t d j) := by
    intro i j
    rw [← mdot_lorentz hL, hrow i, hrow j, mdot_parity]
  have lt2 : ∀ x : Fin 4, (x : ℕ) < 2 → x = 0 ∨ x = 1 := by decide
  have ge2 : ∀ x : Fin 4, ¬ (x : ℕ) < 2 → x = 2 ∨ x = 3 := by decide
  have h0 := lt2 (σ 0) ((hσv 0).2 (by decide))
  have h1 := lt2 (σ 1) ((hσv 1).2 (by decide))
  have h2 := ge2 (σ 2) (fun h => absurd ((hσv 2).1 h) (by decide))
  have h3 := ge2 (σ 3) (fun h => absurd ((hσv 3).1 h) (by decide))
  rcases h0 with h0 | h0
  · have h1' : σ 1 = 1 := by
      rcases h1 with h1 | h1
      · exact absurd (σ.injective (h1.trans h0.symm)) (by decide)
      · exact h1
    rcases h2 with h2 | h2
    · -- `σ` is the identity: compare orientations.
      have h3' : σ 3 = 3 := by
        rcases h3 with h3 | h3
        · exact absurd (σ.injective (h3.trans h2.symm)) (by decide)
        · exact h3
      have hσid : ∀ i, σ i = i := by
        intro i
        fin_cases i <;> first
          | exact h0 | exact h1' | exact h2 | exact h3'
      have hid : ∀ i, Λ *ᵥ family s t d i = eta *ᵥ family s t d i := by
        intro i
        have := hrow i
        rwa [hσid i, parity_eq] at this
      have hmat : Λ * (Matrix.of (family s t d))ᵀ = eta * (Matrix.of (family s t d))ᵀ := by
        ext μ i
        have := congrFun (hid i) μ
        simp only [Matrix.mulVec_apply_eq_sum] at this
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
        exact this
      have hdetE := congrArg Matrix.det hmat
      rw [Matrix.det_mul, Matrix.det_mul, hdet, det_eta, Matrix.det_transpose] at hdetE
      have hz : (Matrix.of (family s t d)).det = 0 := by linarith
      obtain ⟨v, hv0, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
      apply hv0
      have c0 := congrFun hMv 0
      have c1 := congrFun hMv 1
      have c2 := congrFun hMv 2
      have c3 := congrFun hMv 3
      simp only [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_four, Matrix.of_apply, family,
        Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply]
        at c0 c1 c2 c3
      have hv0' : v 0 = 0 := by linarith
      have hv3' : v 3 = 0 := by linarith
      rw [hv0', hv3'] at c2 c3
      have hA : Real.sqrt (4 + t) * v 1 = 0 := by linarith
      have hB : Real.sqrt (4 - t) * v 2 = 0 := by linarith
      have hApos := Real.sqrt_pos.mpr htA
      have hBpos := Real.sqrt_pos.mpr htB
      have hv1' : v 1 = 0 := by
        rcases mul_eq_zero.mp hA with h | h
        · linarith
        · exact h
      have hv2' : v 2 = 0 := by
        rcases mul_eq_zero.mp hB with h | h
        · linarith
        · exact h
      funext i
      fin_cases i <;> simp [hv0', hv1', hv2', hv3']
    · -- `σ` fixes `p, q` and exchanges `a, b`: compare Minkowski products.
      have e02 := hG 0 2
      have e12 := hG 1 2
      have e22 := hG 2 2
      rw [h0, h2] at e02
      rw [h1', h2] at e12
      rw [h2] at e22
      simp only [mdot, family, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
        at e02 e12 e22
      have hs : s = 0 := by linarith
      have hd : d = 0 := by linarith
      have ht : t = 0 := by linarith
      rw [hs, ht, hd] at hsph
      norm_num at hsph
  · -- `σ` exchanges `p` and `q`: their masses differ.
    have e00 := hG 0 0
    rw [h0] at e00
    simp only [mdot, family, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one] at e00
    norm_num at e00
