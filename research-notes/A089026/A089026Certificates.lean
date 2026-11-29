import OMAReductions.R_oeis_a089026_R1

namespace A089026Certificates

open OMA.S_oeis_a089026

/-- Numerator after multiplying the reciprocal-square sum by (n!)². -/
private def clearedNumerator : ℕ → ℕ
  | 0 => 0
  | n + 1 => clearedNumerator n * (n + 1)^2 + n.factorial^2

private theorem cleared_fraction (n : ℕ) :
    ∑ i ∈ Finset.Icc 1 n, (1 : ℚ) / (i : ℚ)^2 =
      (clearedNumerator n : ℚ) / (n.factorial^2 : ℕ) := by
  induction n with
  | zero => simp [clearedNumerator]
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), ih, clearedNumerator,
      Nat.factorial_succ]
    push_cast
    have hf : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    have hs : (n : ℚ) + 1 ≠ 0 := by positivity
    field_simp

private theorem reduced_dvd_cleared (n : ℕ) : wolstenholme n ∣ clearedNumerator n := by
  rw [wolstenholme, cleared_fraction, Rat.natCast_div_eq_divInt]
  have hd : ((n.factorial^2 : ℕ) : ℤ) ≠ 0 := by positivity
  simpa using Int.natAbs_dvd_natAbs.mpr (Rat.num_dvd (clearedNumerator n : ℤ) hd)

/-- Scan successive numerators and denominators modulo M; only their residues are stored. -/
private def scan (M : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | remaining + 1, n, u, v =>
    let square := (n + 1)^2
    let next := (u * square + v) % M
    (next != 0) && scan M remaining (n + 1) next (v * square % M)

private theorem scan_sound (M remaining n u v : ℕ)
    (hu : u ≡ clearedNumerator n [MOD M]) (hv : v ≡ n.factorial^2 [MOD M])
    (passed : scan M remaining n u v = true) :
    ∀ r, n < r → r ≤ n + remaining → ¬ M ∣ wolstenholme r := by
  induction remaining generalizing n u v with
  | zero => omega
  | succ remaining ih =>
    simp only [scan, Bool.and_eq_true, bne_iff_ne] at passed
    have hnum : u * (n+1)^2 + v ≡ clearedNumerator (n+1) [MOD M] :=
      (hu.mul_right _).add hv
    have hden : v * (n+1)^2 % M ≡ (n+1).factorial^2 [MOD M] := by
      rw [Nat.factorial_succ, mul_pow, Nat.mul_comm ((n+1)^2)]
      exact (Nat.mod_modEq _ _).trans (hv.mul_right _)
    intro r hr hlast
    by_cases first : r = n+1
    · subst r
      intro h
      have hz := Nat.modEq_zero_iff_dvd.mpr (h.trans (reduced_dvd_cleared _))
      exact passed.1 (by simpa [Nat.ModEq] using hnum.trans hz)
    · exact ih _ _ _ ((Nat.mod_modEq _ _).trans hnum) hden passed.2 r (by omega) (by omega)

/-- Check the positive prefixes up to and including limit for a factor M. -/
def prefixesPass (M limit : ℕ) : Bool := scan M limit 0 0 1

theorem no_factor_of_prefixesPass {M limit : ℕ} (passed : prefixesPass M limit = true)
    {r : ℕ} (hr : 0 < r) (hle : r ≤ limit) : ¬ M ∣ wolstenholme r :=
  scan_sound M limit 0 0 1 (by rfl) (by simp [Nat.ModEq]) passed r hr (by omega)

/-- True certifies that no positive first digit produces a numerator divisible by p². -/
def firstDigitsPass (p : ℕ) : Bool := prefixesPass (p^2) (p-1)

/-- One successful finite scan excludes p³ at every positive index. -/
theorem no_cube_of_scan {p : ℕ} (hp : p.Prime) (passed : firstDigitsPass p = true) :
    ∀ m, 0 < m → ¬ p^3 ∣ wolstenholme m := by
  have clean (r : ℕ) (hr : 0 < r) (hlt : r < p) : ¬ p^2 ∣ wolstenholme r :=
    no_factor_of_prefixesPass (M := p^2) (limit := p-1) passed hr (by omega)
  apply OMA.R_oeis_a089026_R1.no_cube_of_two_digit_check hp
  · exact fun r hr hlt hc => clean r hr hlt ((pow_dvd_pow p (by decide : 2 ≤ 3)).trans hc)
  · exact fun r hr hlt hs => False.elim (clean r hr hlt hs)

-- For 7 the first digit 3 has numerator 49, so its seven children need inspection.
private theorem seven (m : ℕ) (hm : 0 < m) : ¬ 7^3 ∣ wolstenholme m := by
  apply OMA.R_oeis_a089026_R1.no_cube_of_two_digit_check (p := 7) (by decide) _ _ m hm
  · have h : ∀ r : Fin 7, 0 < r.val → ¬ 7^3 ∣ wolstenholme r.val := by decide +kernel
    exact fun r hr hlt => h ⟨r, hlt⟩ hr
  · have h : ∀ r j : Fin 7, 0 < r.val → 7^2 ∣ wolstenholme r.val →
        ¬ 7^2 ∣ wolstenholme (r.val * 7 + j.val) := by decide +kernel
    exact fun r hr hlt hdiv j hj => h ⟨r, hlt⟩ ⟨j, hj⟩ hr hdiv

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem small_scans :
    ∀ p : Fin 1104, p.val.Prime → p.val ≠ 7 → firstDigitsPass p.val = true := by
  decide +kernel

theorem no_cube_through_1103 {p : ℕ} (hp : p.Prime) (bound : p ≤ 1103) :
    ∀ m, 0 < m → ¬ p^3 ∣ wolstenholme m := by
  by_cases h : p = 7
  · subst p
    exact seven
  · exact no_cube_of_scan hp (small_scans ⟨p, by omega⟩ hp h)

-- This prime has two first digits with square divisibility. Test modulo its cube.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem exceptional_prefix_scan : prefixesPass (16843^3) (16843-1) = true := by
  decide +kernel

theorem no_first_digit_cube_16843 {r : ℕ} (hr : 0 < r) (hlt : r < 16843) :
    ¬ 16843^3 ∣ wolstenholme r :=
  no_factor_of_prefixesPass exceptional_prefix_scan hr (by omega)

end A089026Certificates
