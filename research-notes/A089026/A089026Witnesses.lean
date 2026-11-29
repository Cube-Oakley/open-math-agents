import OMAReductions.R_oeis_a089026_R1_H1_R1
import A089026Certificates

/-!
Descent for counterexamples to the Eldar–Ordowski conjecture.
The modular block lemma and the small-prime exclusion below are copied from
the project's merged oeis-a089026.R1 since these are private in that module.
-/
namespace A089026Witnesses

open OMA.S_oeis_a089026

private theorem block_and_parent :
    (∀ {p t : ℕ}, p.Prime → 3 < p → 0 < t →
      (p ∣ wolstenholme (t*p - 1) ↔ p^3 ∣ wolstenholme (t-1))) ∧
    (∀ {p : ℕ}, p.Prime → ∀ m : ℕ, p ∣ wolstenholme m → p^2 ∣ wolstenholme (m/p)) := by
  /- Rationals admitting a denominator prime to p. -/
  let localIntegers {p : ℕ} (hp : p.Prime) : AddSubgroup ℚ := {
    carrier := {x | ∃ a : ℤ, ∃ b : ℕ, ¬p ∣ b ∧ x * b = a}
    zero_mem' := ⟨0, 1, hp.not_dvd_one, by simp⟩
    add_mem' := by
      rintro x y ⟨a,b,hb,hx⟩ ⟨c,d,hd,hy⟩
      refine ⟨a*d+c*b, b*d, fun h => (hp.dvd_mul.mp h).elim hb hd, ?_⟩
      push_cast
      linear_combination (d : ℚ)*hx + (b : ℚ)*hy
    neg_mem' := by
      rintro x ⟨a,b,hb,hx⟩
      exact ⟨-a,b,hb,by simp [hx]⟩ }

  have local_div_power_iff {p e : ℕ} (hp : p.Prime) (he : e ≠ 0) (x : ℚ) :
      x / (p : ℚ)^e ∈ localIntegers hp ↔ p^e ∣ x.num.natAbs := by
    have pn : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    constructor
    · rintro ⟨a,b,hb,h⟩
      have cross : x.num * (b : ℤ) = (p : ℤ)^e * (a * x.den) := by
        have hc : (x.num : ℚ) * (b : ℚ) = (p : ℚ)^e * ((a : ℚ) * x.den) := by
          rw [← Rat.mul_den_eq_num]
          field_simp [pn] at h
          linear_combination (x.den : ℚ) * h
        exact_mod_cast hc
      have dv : ((p^e : ℕ) : ℤ) ∣ x.num * (b : ℤ) := ⟨_, by simpa using cross⟩
      have hd := Int.natCast_dvd.mp dv
      exact ((hp.coprime_iff_not_dvd.mpr hb).pow_left e).dvd_of_dvd_mul_right (by simpa [Int.natAbs_mul] using hd)
    · intro hd
      have hden : ¬p ∣ x.den := fun h =>
        Nat.not_coprime_of_dvd_of_dvd hp.one_lt ((dvd_pow_self p he).trans hd) h x.reduced
      obtain ⟨a, ha⟩ := Int.natCast_dvd.mpr hd
      refine ⟨a, x.den, hden, ?_⟩
      have hv := congrArg (fun z : ℤ => (z : ℚ)) ha
      push_cast at hv
      rw [← Rat.mul_den_eq_num] at hv
      field_simp [pn]
      linear_combination hv

  let term (k : ℕ) : ℚ := 1 / (k : ℚ)^2
  let prefixSum (n : ℕ) : ℚ := ∑ i ∈ Finset.range n, term i

  have split_zero {n : ℕ} (hn : 0 < n) (f : ℕ → ℚ) :
      ∑ i ∈ Finset.range n, f i = (∑ i ∈ Finset.Icc 1 (n-1), f i) + f 0 := by
    have h : Finset.Icc 1 (n-1) = (Finset.range n).erase 0 := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_erase, Finset.mem_range]
      omega
    rw [h, Finset.sum_erase_add _ _ (Finset.mem_range.mpr hn)]

  have prefix_num {n : ℕ} (hn : 0 < n) :
      (prefixSum n).num.natAbs = wolstenholme (n-1) := by
    simp [prefixSum, split_zero hn, term, wolstenholme]

  have term_shift {p : ℕ} (hp : p.Prime) (t j : ℕ) (hj : j ∈ Finset.Icc 1 (p-1)) :
      (term (t*p+j) - term j) / p ∈ localIntegers hp := by
    obtain ⟨hpos,hlt⟩ := Finset.mem_Icc.mp hj
    have hjp : ¬p ∣ j := Nat.not_dvd_of_pos_of_lt hpos (by omega)
    have hkp : ¬p ∣ t*p+j := fun h => hjp ((Nat.dvd_add_right (dvd_mul_left p t)).mp h)
    have hden : ¬p ∣ (t*p+j)^2 * j^2 := fun h =>
      (hp.dvd_mul.mp h).elim (fun h' => hkp (hp.dvd_of_dvd_pow h')) (fun h' => hjp (hp.dvd_of_dvd_pow h'))
    refine ⟨-(t : ℤ) * (2*j+t*p), (t*p+j)^2 * j^2, hden, ?_⟩
    have hjq : (j : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hpos
    have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hkq : (t : ℚ)*p+j ≠ 0 := by positivity
    simp only [term, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Int.cast_mul, Int.cast_neg,
      Int.cast_natCast, Int.cast_add, Int.cast_ofNat]
    field_simp
    ring

  have block_difference {p : ℕ} (hp : p.Prime) (hlt : 3 < p) (t : ℕ) :
      (prefixSum (t*p) - prefixSum t / (p : ℚ)^2) / p ∈ localIntegers hp := by
    have pn : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hprime : prefixSum p / p ∈ localIntegers hp := by
      have hd := OMA.R_oeis_a089026_R1.prime_case p hp hlt
      simp only [a, if_pos hp] at hd
      have hdv : p ∣ wolstenholme (p - 1) := dvd_trans (dvd_of_eq hd) (Nat.gcd_dvd_right _ _)
      simpa [prefix_num hp.pos] using
        (local_div_power_iff (e := 1) hp (by decide) (prefixSum p)).mpr (by simpa [prefix_num hp.pos] using hdv)
    induction t with
    | zero => simp [prefixSum]
    | succ t ih =>
      have hsum := (localIntegers hp).sum_mem (term_shift hp t)
      convert (localIntegers hp).add_mem ((localIntegers hp).add_mem ih hsum) hprime using 1
      dsimp only [prefixSum]
      rw [Nat.succ_mul, Finset.sum_range_add, Finset.sum_range_succ, ← Finset.sum_div,
        Finset.sum_sub_distrib, split_zero hp.pos (fun j => term (t*p+j)), split_zero hp.pos term]
      simp only [term, Nat.cast_mul, mul_pow, Nat.cast_zero, zero_pow (by decide : 2 ≠ 0),
        div_zero, add_zero, div_mul_eq_div_div]
      ring

  /- A prime dividing n = t*p detects a failure precisely at a cube divisor
  of the earlier reduced numerator. The equivalence also holds for t = 1. -/
  have prime_divides_iff_cube {p t : ℕ} (hp : p.Prime) (hlt : 3 < p) (ht : 0 < t) :
      p ∣ wolstenholme (t*p - 1) ↔ p^3 ∣ wolstenholme (t-1) := by
    have htp := Nat.mul_pos ht hp.pos
    rw [← prefix_num htp, ← prefix_num ht]
    have left := local_div_power_iff (e := 1) hp (by decide) (prefixSum (t*p))
    simp only [pow_one] at left
    rw [← left, ← local_div_power_iff hp (by decide : 3 ≠ 0)]
    have hb := block_difference hp hlt t
    constructor
    · intro h
      convert (localIntegers hp).sub_mem h hb using 1; ring
    · intro h
      convert (localIntegers hp).add_mem h hb using 1; ring


  have prefix_succ (m : ℕ) : prefixSum (m+1) = prefixSum m + term m :=
    Finset.sum_range_succ _ _

  -- Strip all multiples of p; the remaining summands have denominators prime to p.
  have strip_multiples {p : ℕ} (hp : p.Prime) (m : ℕ) :
      prefixSum (m+1) - prefixSum (m/p+1) / (p : ℚ)^2 ∈ localIntegers hp := by
    induction m with
    | zero => simp [prefixSum, term]
    | succ m ih =>
      by_cases h : p ∣ m+1
      · have hfactor : (m/p+1)*p = m+1 := by
          rw [← Nat.succ_div_of_dvd h, Nat.div_mul_cancel h]
        have hterm : term (m+1) = term (m/p+1) / (p : ℚ)^2 := by
          change 1/((m+1 : ℕ) : ℚ)^2 = _
          rw [← hfactor]
          simp [term, Nat.cast_mul, mul_pow, div_mul_eq_div_div]
        rw [Nat.succ_div_of_dvd h, prefix_succ (m+1), prefix_succ (m/p+1), hterm]
        convert ih using 1; ring
      · have hm : (m+1 : ℚ) ≠ 0 := by positivity
        have hu : term (m+1) ∈ localIntegers hp := by
          refine ⟨1,(m+1)^2, fun h' => h (hp.dvd_of_dvd_pow h'), ?_⟩
          simp [term, hm]
        rw [Nat.succ_div_of_not_dvd h, prefix_succ (m+1)]
        convert (localIntegers hp).add_mem ih hu using 1; ring

  have mul_nat_local {p : ℕ} (hp : p.Prime) {x : ℚ} (hx : x ∈ localIntegers hp) (n : ℕ) :
      (n : ℚ)*x ∈ localIntegers hp := by simpa [nsmul_eq_mul] using (localIntegers hp).nsmul_mem hx n

  have parent_square {p : ℕ} (hp : p.Prime) (m : ℕ) (h : p ∣ wolstenholme m) :
      p^2 ∣ wolstenholme (m/p) := by
    have iff_mem (j : ℕ) : prefixSum (j+1) / (p : ℚ) ∈ localIntegers hp ↔ p ∣ wolstenholme j := by
      simpa only [pow_one, prefix_num (Nat.succ_pos j), Nat.succ_sub_one] using
        local_div_power_iff (e := 1) hp (by decide) (prefixSum (j+1))
    have pn : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hloc := mul_nat_local hp ((iff_mem m).mpr h) p
    have hdiff := (localIntegers hp).sub_mem hloc (strip_multiples hp m)
    have hs := (local_div_power_iff (e := 2) hp (by decide) (prefixSum (m/p+1))).mp
    simp only [prefix_num (Nat.succ_pos (m/p)), Nat.succ_sub_one] at hs
    apply hs
    convert hdiff using 1
    field_simp; ring
  exact ⟨prime_divides_iff_cube, parent_square⟩

private theorem small_primes {p : ℕ} (hp : p.Prime) (hp3 : p ≤ 3) (m : ℕ) (hm : 0 < m) :
    ¬ p ∣ wolstenholme m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hs : m < p
    · have hp2 := hp.two_le
      have two : Finset.Icc 1 2 = ({1,2} : Finset ℕ) := by ext x; simp; omega
      interval_cases p <;> interval_cases m <;> norm_num [wolstenholme, two]
    · exact fun h => ih (m/p) (Nat.div_lt_self hm hp.one_lt)
        (Nat.div_pos (by omega) hp.pos) ((dvd_pow_self p (by decide : 2 ≠ 0)).trans (block_and_parent.2 hp m h))


/-- An exponent at least two witnesses failure for some power of p precisely
when its square witnesses failure. -/
theorem some_power_iff_square {p : ℕ} (hp : p.Prime) (h3 : 3<p) :
    (∃ k : ℕ, 2≤k ∧ p ∣ wolstenholme (p^k-1)) ↔ p ∣ wolstenholme (p^2-1) := by
  constructor
  · rintro ⟨k,hk,hd⟩
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases eq : k=1
      · subst k; exact hd
      · apply ih (by omega)
        rw [pow_succ] at hd
        exact (dvd_pow_self p (by decide : 3 ≠ 0)).trans
          ((block_and_parent.1 hp h3 (pow_pos hp.pos k)).mp hd)
  · exact fun h => ⟨2,le_rfl,h⟩

/-- The prime-power subproblem at p≥7 coincides with the order-five
Wolstenholme binomial obstruction. -/
theorem prime_power_iff_binomial {p : ℕ} (hp : p.Prime) (h7 : 7≤p) :
    (∃ k : ℕ, 2≤k ∧ p ∣ wolstenholme (p^k-1)) ↔
      (2*p-1).choose (p-1) ≡ 1 [MOD p^5] := by
  rw [some_power_iff_square hp (by omega),pow_two,block_and_parent.1 hp (by omega) hp.pos]
  exact OMA.R_oeis_a089026_R1_H1_R1.endpoint_iff_binomial hp h7

/-- Any violating prime divisor which occurs repeatedly yields a strictly
smaller composite witness with the same violating prime. -/
theorem smaller_of_square_dvd {p n : ℕ} (hp : p.Prime) (h7 : 7<p)
    (hn : 0<n) (hs : p^2 ∣ n) (hd : p ∣ wolstenholme (n-1)) :
    ∃ m : ℕ, 3 < m ∧ m < n ∧ (¬ m.Prime) ∧ p ∣ m ∧ p ∣ wolstenholme (m-1) := by
  obtain ⟨v,hv⟩ := hs
  have vpos : 0 < v := by
    by_contra! hz
    have hv0 : v=0 := by omega
    rw [hv,hv0,mul_zero] at hn
    omega
  have fact : n=(p*v)*p := by rw [hv]; ring
  have pcube := (block_and_parent.1 hp (by omega) (Nat.mul_pos hp.pos vpos)).mp (fact ▸ hd)
  by_cases h1 : v=1
  · subst v
    simp only [mul_one] at pcube hv
    have half := (OMA.R_oeis_a089026_R1_H1_R1.central_iff_endpoint hp h7).mpr pcube
    let t := p/2 + 1
    have ht : t<p := by dsimp [t]; omega
    have ht2 : 1<t := by dsimp [t]; omega
    refine ⟨t*p,by nlinarith, ?_, Nat.not_prime_mul (by omega) hp.ne_one,dvd_mul_left p t,?_⟩
    · rw [hv,pow_two]
      exact Nat.mul_lt_mul_of_pos_right ht hp.pos
    · apply (block_and_parent.1 hp (by omega) (by omega)).mpr
      simpa [t] using half
  · have h2 : 1<v := by omega
    refine ⟨p*v,by nlinarith, ?_, Nat.not_prime_mul hp.ne_one (by omega),dvd_mul_right p v,?_⟩
    · rw [fact]
      simpa using Nat.mul_lt_mul_of_pos_left hp.one_lt (Nat.mul_pos hp.pos vpos)
    · exact (dvd_pow_self p (by decide : 3 ≠ 0)).trans pcube

/-- Every counterexample yields one at or below the same input with the
same offending prime occurring to exponent exactly one. -/
theorem simple_witness_le {p : ℕ} (hp : p.Prime) (n : ℕ)
    (hn : 3 < n) (hc : ¬ n.Prime) (hpn : p ∣ n) (hd : p ∣ wolstenholme (n-1)) :
    ∃ m : ℕ, 3 < m ∧ m ≤ n ∧ (¬ m.Prime) ∧ p ∣ m ∧ (¬ p^2 ∣ m) ∧ p ∣ wolstenholme (m-1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases sq : p^2 ∣ n
    · by_cases big : 7 < p
      · obtain ⟨m,hm,hlt,hmcomp,hpm,hdm⟩ := smaller_of_square_dvd hp big (by omega) sq hd
        obtain ⟨r,hr,hle,rest⟩ := ih m hlt hm hmcomp hpm hdm
        exact ⟨r,hr,hle.trans hlt.le,rest⟩
      · by_cases gt : 3 < p
        · obtain ⟨v,hv⟩ := sq
          have fact : n=(p*v)*p := by rw [hv]; ring
          have vpos : 0 < v := by
            by_contra! hz
            have hv0 : v=0 := by omega
            rw [hv,hv0,mul_zero] at hn
            omega
          have hpos : 1 < p*v := by nlinarith
          have cube := (block_and_parent.1 hp gt (by omega : 0 < p*v)).mp (fact ▸ hd)
          exact False.elim (A089026Certificates.no_cube_through_1103 hp (by omega) _ (by omega) cube)
        · exact False.elim (small_primes hp (by omega) (n-1) (by omega) hd)
    · exact ⟨n,hn,le_rfl,hc,hpn,sq,hd⟩

/-- It suffices to check prime divisors of multiplicity one in composite inputs. -/
theorem conjecture_iff_simple_divisors :
    (∀ n : ℕ, 3 < n → a n = Nat.gcd n (wolstenholme (n-1))) ↔
    ∀ p n : ℕ, p.Prime → 3 < n → (¬ n.Prime) → p ∣ n → (¬ p^2 ∣ n) →
      ¬ p ∣ wolstenholme (n-1) := by
  constructor
  · intro hall p n hp hn hc hpn _ hd
    have h := hall n hn
    rw [a,if_neg hc] at h
    exact hp.not_dvd_one (h.symm ▸ Nat.dvd_gcd hpn hd)
  · intro simple n hn
    by_cases hp : n.Prime
    · exact OMA.R_oeis_a089026_R1.prime_case n hp hn
    · rw [a,if_neg hp,eq_comm]
      by_contra hne
      obtain ⟨p,hprime,d⟩ := Nat.exists_prime_and_dvd hne
      obtain ⟨m,hm,_,hc,hpm,hs,hd⟩ := simple_witness_le hprime n hn hp
        (d.trans (Nat.gcd_dvd_left _ _)) (d.trans (Nat.gcd_dvd_right _ _))
      exact simple p m hprime hm hc hpm hs hd

end A089026Witnesses
