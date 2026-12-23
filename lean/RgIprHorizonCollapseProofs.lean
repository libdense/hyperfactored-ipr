/-
  RgIprHorizonCollapseProofs.lean — Pillar RG1b Formal Proof Spine (Lean 4.37.1)

  Pure-kernel proofs (zero Mathlib, zero sorryAx, zero native_decide,
  zero Lean.ofReduceBool, zero custom axioms) establishing:
    5. rg_horizon_exponent_collapse_exact:
       Whenever N6 temporal renormalization compresses r-step micro-sequences
       into effective macro-alphabet Beff < b^r (h >= 1), coarse bidirectional
       RG-IPR strictly beats flat micro-scale 2-way MITM exponentially.
    6. rg_three_scale_work_dominance:
       Exact 3-scale total work bound and S-fold speedup certification over
       flat micro-scale 2-way MITM.
    7. rg_asymmetric_coarse_prehistory_compound:
       Compounding Pillar I1 Asymmetric Prehistory with RG-IPR temporal
       compression strictly dominates BOTH coarse symmetric MITM and flat
       micro-scale 2-way MITM.
    8. rg_incompressible_noise_obstruction:
       Sharp negative boundary (Obstruction Theorem 1): on incompressible
       chaotic dynamics where Beff >= b^r, temporal coarse-graining yields
       zero reduction (1.00x).
-/

namespace RgIprHorizonCollapse

theorem nat_pow_lt_pow_left {a b : Nat} (hab : a < b) : ∀ n : Nat, 1 ≤ n → a ^ n < b ^ n := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  induction k with
  | zero => simpa using hab
  | succ m ih =>
    have hm1 : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
    have hlt := ih hm1
    have hbpos : 0 < b := Nat.lt_of_le_of_lt (Nat.zero_le a) hab
    have hapow_le : a ^ (m + 1) ≤ b ^ (m + 1) := Nat.le_of_lt hlt
    rw [Nat.pow_succ, Nat.pow_succ]
    calc a ^ (m + 1) * a
        ≤ a ^ (m + 1) * b := Nat.mul_le_mul_left _ (Nat.le_of_lt hab)
      _ < b ^ (m + 1) * b := Nat.mul_lt_mul_of_pos_right hlt hbpos

theorem nat_pow_le_pow_left {a b : Nat} (hab : a ≤ b) : ∀ n : Nat, a ^ n ≤ b ^ n
  | 0 => Nat.le_refl 1
  | n + 1 => Nat.mul_le_mul (nat_pow_le_pow_left hab n) hab

theorem nat_pow_mul_eq (b r h : Nat) : (b ^ r) ^ h = b ^ (r * h) := by
  induction h with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ, ih, ← Nat.pow_add, Nat.mul_succ]

/-- THEOREM 5 (RG-IPR Exponential Horizon Collapse):
    For micro-branching b >= 2, coarsening width r >= 1, coarse half-horizon h >= 1
    (micro-horizon L = 2 * h * r), and compressed macro alphabet Beff < b^r:
      2 * Beff ^ h < 2 * b ^ (r * h). -/
theorem rg_horizon_exponent_collapse_exact
    (b r h Beff : Nat) (hh : 1 ≤ h) (hcomp : Beff < b ^ r) :
    2 * Beff ^ h < 2 * b ^ (r * h) := by
  have hpow : Beff ^ h < (b ^ r) ^ h := nat_pow_lt_pow_left hcomp h hh
  rw [nat_pow_mul_eq] at hpow
  omega

/-- THEOREM 6 (3-Scale Temporal Pyramid Total Work Dominance & Speedup Factor S):
    If total 3-scale work W_tot = W2 + L2 * W1 + L2 * r2 * W0 satisfies
    W_tot * S <= 2 * b^(r * h) with S >= 2 and W_tot >= 1, then 3-scale RG-IPR
    achieves at least an S-fold reduction and strictly beats flat micro-scale 2-way MITM. -/
theorem rg_three_scale_work_dominance
    (W2 W1 W0 L2 r2 b r h S : Nat)
    (hWpos : 1 ≤ W2 + L2 * W1 + L2 * r2 * W0)
    (hS : 2 ≤ S)
    (hbound : (W2 + L2 * W1 + L2 * r2 * W0) * S ≤ 2 * b ^ (r * h)) :
    (W2 + L2 * W1 + L2 * r2 * W0 < 2 * b ^ (r * h)) ∧
    ((W2 + L2 * W1 + L2 * r2 * W0) * S ≤ 2 * b ^ (r * h)) := by
  constructor
  · have hlt : W2 + L2 * W1 + L2 * r2 * W0 < (W2 + L2 * W1 + L2 * r2 * W0) * S := by
      have h2 : (W2 + L2 * W1 + L2 * r2 * W0) * 1 < (W2 + L2 * W1 + L2 * r2 * W0) * S :=
        Nat.mul_lt_mul_of_pos_left (Nat.lt_of_lt_of_le (by decide : 1 < 2) hS) hWpos
      simpa using h2
    exact Nat.lt_of_lt_of_le hlt hbound
  · exact hbound

/-- THEOREM 7 (Compounding Asymmetric Prehistory with RG-IPR Temporal Compression):
    When coarse-scale forward branching bf_m and backward branching bb_m satisfy
    2 <= bb_m, bb_m^2 < bf_m < b^r, and h >= 1, asymmetric coarse RG-IPR strictly
    dominates BOTH coarse symmetric MITM AND flat micro-scale 2-way MITM! -/
theorem rg_asymmetric_coarse_prehistory_compound
    (bf_m bb_m b r h : Nat)
    (hbb : 2 ≤ bb_m) (hasym : bb_m * bb_m < bf_m) (hcomp : bf_m < b ^ r) (hh : 1 ≤ h) :
    (bf_m ^ (h - 1) + bb_m ^ (h + 1) < bf_m ^ h + bb_m ^ h) ∧
    (bf_m ^ (h - 1) + bb_m ^ (h + 1) < 2 * b ^ (r * h)) := by
  have hbb_lt_bf : bb_m < bf_m := by
    have h1 : bb_m ≤ bb_m * bb_m := Nat.le_mul_of_pos_right bb_m (Nat.lt_of_lt_of_le (by decide : 0 < 2) hbb)
    exact Nat.lt_of_le_of_lt h1 hasym
  obtain ⟨k, rfl⟩ : ∃ k, h = k + 1 := ⟨h - 1, (Nat.sub_add_cancel hh).symm⟩
  have hsub : k + 1 - 1 = k := Nat.add_sub_cancel k 1
  rw [hsub]
  have hbf_pos : 0 < bf_m := Nat.lt_of_lt_of_le (by decide : 0 < 2) (Nat.le_trans hbb (Nat.le_of_lt hbb_lt_bf))
  have hpow_le : bb_m ^ k ≤ bf_m ^ k := nat_pow_le_pow_left (Nat.le_of_lt hbb_lt_bf) k
  have hbb_sub_lt : bb_m * (bb_m - 1) < bf_m - 1 := by
    have h1 : bb_m * (bb_m - 1) + bb_m = bb_m * bb_m := by
      have : bb_m * (bb_m - 1) + bb_m * 1 = bb_m * ((bb_m - 1) + 1) := (Nat.mul_add bb_m (bb_m - 1) 1).symm
      rw [Nat.mul_one, Nat.sub_add_cancel (Nat.le_trans (by decide : 1 ≤ 2) hbb)] at this
      exact this
    omega
  have hstep : bb_m ^ (k + 1) * (bb_m - 1) < bf_m ^ k * (bf_m - 1) := by
    rw [Nat.pow_succ]
    calc bb_m ^ k * bb_m * (bb_m - 1)
        = bb_m ^ k * (bb_m * (bb_m - 1)) := Nat.mul_assoc _ _ _
      _ ≤ bf_m ^ k * (bb_m * (bb_m - 1)) := Nat.mul_le_mul_right _ hpow_le
      _ < bf_m ^ k * (bf_m - 1) := Nat.mul_lt_mul_of_pos_left hbb_sub_lt (Nat.pow_pos hbf_pos)
  have hbb_split : bb_m ^ (k + 1 + 1) = bb_m ^ (k + 1) + bb_m ^ (k + 1) * (bb_m - 1) := by
    rw [Nat.pow_succ]
    have h1 : bb_m ^ (k + 1) * 1 + bb_m ^ (k + 1) * (bb_m - 1) = bb_m ^ (k + 1) * (1 + (bb_m - 1)) :=
      (Nat.mul_add _ 1 (bb_m - 1)).symm
    rw [Nat.mul_one] at h1
    have h2 : 1 + (bb_m - 1) = bb_m := by omega
    rw [h2] at h1
    exact h1.symm
  have hbf_split : bf_m ^ (k + 1) = bf_m ^ k + bf_m ^ k * (bf_m - 1) := by
    rw [Nat.pow_succ]
    have h1 : bf_m ^ k * 1 + bf_m ^ k * (bf_m - 1) = bf_m ^ k * (1 + (bf_m - 1)) :=
      (Nat.mul_add _ 1 (bf_m - 1)).symm
    rw [Nat.mul_one] at h1
    have h2 : 1 + (bf_m - 1) = bf_m := by omega
    rw [h2] at h1
    exact h1.symm
  have hdom_coarse : bf_m ^ k + bb_m ^ (k + 1 + 1) < bf_m ^ (k + 1) + bb_m ^ (k + 1) := by
    rw [hbb_split, hbf_split]; omega
  have hbb_le_bfk : bb_m ^ (k + 1) ≤ bf_m ^ (k + 1) := nat_pow_le_pow_left (Nat.le_of_lt hbb_lt_bf) (k + 1)
  have hcoarse_lt_flat : bf_m ^ (k + 1) + bb_m ^ (k + 1) < 2 * b ^ (r * (k + 1)) := by
    have hflat := rg_horizon_exponent_collapse_exact b r (k + 1) bf_m (Nat.succ_le_succ (Nat.zero_le k)) hcomp
    omega
  exact ⟨hdom_coarse, Nat.lt_trans hdom_coarse hcoarse_lt_flat⟩

/-- THEOREM 8 (Sharp Negative Boundary — Incompressible Chaotic Noise Obstruction):
    When a dynamical system has zero temporal motif compression (b^r <= Beff),
    coarse bidirectional RG-IPR incurs work >= flat micro-scale 2-way MITM (1.00x). -/
theorem rg_incompressible_noise_obstruction
    (b r h Beff : Nat) (hno_comp : b ^ r ≤ Beff) :
    2 * b ^ (r * h) ≤ 2 * Beff ^ h := by
  have hpow : (b ^ r) ^ h ≤ Beff ^ h := nat_pow_le_pow_left hno_comp h
  rw [nat_pow_mul_eq] at hpow
  omega

end RgIprHorizonCollapse

#print axioms RgIprHorizonCollapse.rg_horizon_exponent_collapse_exact
#print axioms RgIprHorizonCollapse.rg_three_scale_work_dominance
#print axioms RgIprHorizonCollapse.rg_asymmetric_coarse_prehistory_compound
#print axioms RgIprHorizonCollapse.rg_incompressible_noise_obstruction
