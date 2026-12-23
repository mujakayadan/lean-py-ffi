namespace VerifiedLedger

/-- Clamp an `Int64` value into `[lo, hi]`. -/
@[export vl_clamp_i64]
def clampI64 (x lo hi : Int64) : Int64 :=
  if x < lo then lo
  else if x > hi then hi
  else x

/-- Formal guarantee: whenever `lo ≤ hi`, `clampI64 x lo hi` lies in `[lo, hi]`. -/
theorem clampI64_bounds (x lo hi : Int64) (h : lo ≤ hi) :
    lo ≤ clampI64 x lo hi ∧ clampI64 x lo hi ≤ hi := by
  unfold clampI64
  rw [Int64.le_iff_toInt_le] at h
  split
  · constructor
    · exact Int64.le_refl lo
    · exact Int64.le_iff_toInt_le.mpr h
  · rename_i hnotlt
    rw [Int64.lt_iff_toInt_lt] at hnotlt
    split
    · constructor
      · exact Int64.le_iff_toInt_le.mpr h
      · exact Int64.le_refl hi
    · rename_i hnotgt
      change ¬hi < x at hnotgt
      rw [Int64.lt_iff_toInt_lt] at hnotgt
      constructor
      · exact Int64.le_iff_toInt_le.mpr (by omega)
      · exact Int64.le_iff_toInt_le.mpr (by omega)

/-- Add `delta` to `balance`. Verified under non-negative non-overflowing bounds. -/
@[export vl_add_i64]
def addI64 (balance delta : Int64) : Int64 :=
  balance + delta

/-- Formal guarantee: exact integer addition without wraparound when within bounds. -/
theorem addI64_exact (balance delta : Int64)
    (h1 : 0 ≤ balance.toInt)
    (h2 : 0 ≤ delta.toInt)
    (h3 : balance.toInt + delta.toInt ≤ Int64.maxValue.toInt) :
    (addI64 balance delta).toInt = balance.toInt + delta.toInt := by
  unfold addI64
  rw [Int64.toInt_add]
  have hmax : Int64.maxValue.toInt = 2 ^ 63 - 1 := by decide
  rw [Int.bmod_eq_of_le (by omega) (by omega)]

/-- Closed-form triangle sum `0 + 1 + ... + n` in `UInt64`. -/
@[export vl_triangle_u64]
def triangleU64 (n : UInt64) : UInt64 :=
  (n * (n + 1)) / 2

/-- Formal guarantee: `2 * triangleU64 n = n * (n + 1)` when `n < 2^31` (no `UInt64` overflow). -/
theorem triangleU64_spec (n : UInt64) (h : n.toNat < 2 ^ 31) :
    2 * (triangleU64 n).toNat = n.toNat * (n.toNat + 1) := by
  unfold triangleU64
  have h1 : (n + 1).toNat = n.toNat + 1 := by
    rw [UInt64.toNat_add]
    have h1val : (1 : UInt64).toNat = 1 := rfl
    rw [h1val]
    exact Nat.mod_eq_of_lt (by omega)
  have hmul_lt : n.toNat * (n.toNat + 1) < 2 ^ 64 := by
    have hsq : n.toNat * (n.toNat + 1) ≤ 2 ^ 31 * 2 ^ 31 :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  have hmul : (n * (n + 1)).toNat = n.toNat * (n.toNat + 1) := by
    rw [UInt64.toNat_mul, h1]
    exact Nat.mod_eq_of_lt hmul_lt
  have hdiv : ((n * (n + 1)) / 2).toNat = (n.toNat * (n.toNat + 1)) / 2 := by
    rw [UInt64.toNat_div, hmul]
    rfl
  rw [hdiv]
  have heven : 2 ∣ n.toNat * (n.toNat + 1) := by
    rcases Nat.mod_two_eq_zero_or_one n.toNat with h0 | h1'
    · refine ⟨(n.toNat / 2) * (n.toNat + 1), ?_⟩
      have hn : n.toNat = 2 * (n.toNat / 2) := by omega
      calc
        n.toNat * (n.toNat + 1) = (2 * (n.toNat / 2)) * (n.toNat + 1) := by rw [← hn]
        _ = 2 * ((n.toNat / 2) * (n.toNat + 1)) := by rw [Nat.mul_assoc]
    · refine ⟨n.toNat * ((n.toNat + 1) / 2), ?_⟩
      have hn1 : n.toNat + 1 = 2 * ((n.toNat + 1) / 2) := by omega
      calc
        n.toNat * (n.toNat + 1) = n.toNat * (2 * ((n.toNat + 1) / 2)) := by rw [← hn1]
        _ = 2 * (n.toNat * ((n.toNat + 1) / 2)) := by rw [Nat.mul_left_comm]
  exact Nat.mul_div_cancel' heven

/-- Check whether an amount is strictly positive and within a daily cap. -/
@[export vl_within_cap]
def withinCap (amount cap : Int64) : Bool :=
  0 < amount && amount ≤ cap

theorem withinCap_iff (amount cap : Int64) :
    withinCap amount cap = true ↔ (0 < amount ∧ amount ≤ cap) := by
  unfold withinCap
  simp [Bool.and_eq_true, decide_eq_true_eq]

/-- Format a receipt string (demonstrates leak-free UTF-8 `String` FFI marshaling). -/
@[export vl_format_receipt]
def formatReceipt (account : String) (amount : Int64) : String :=
  s!"{account}:{amount}"

/-- Reverse a `ByteArray` (demonstrates `bytes` FFI marshaling). -/
@[export vl_reverse_bytes]
def reverseBytes (data : ByteArray) : ByteArray :=
  ByteArray.mk data.data.reverse

theorem reverseBytes_size (data : ByteArray) :
    (reverseBytes data).size = data.size := by
  exact Array.size_reverse

/-- Multiply every element of an `Array UInt64` by `factor`. -/
@[export vl_scale_u64_array]
def scaleU64Array (xs : Array UInt64) (factor : UInt64) : Array UInt64 :=
  xs.map (· * factor)

theorem scaleU64Array_size (xs : Array UInt64) (factor : UInt64) :
    (scaleU64Array xs factor).size = xs.size := by
  unfold scaleU64Array
  simp

/-- Sum an `Array Int64` with wrapping `Int64` addition. -/
@[export vl_sum_i64_array]
def sumI64Array (xs : Array Int64) : Int64 :=
  xs.foldl (· + ·) 0

theorem sumI64Array_empty : sumI64Array #[] = 0 := by
  rfl

/-- Checked `Int64` division returning `Option Int64` (`none` on zero divisor). -/
@[export vl_safe_div_i64]
def safeDivI64 (num denom : Int64) : Option Int64 :=
  if denom == 0 then none else some (num / denom)

theorem safeDivI64_zero (num : Int64) : safeDivI64 num 0 = none := by
  unfold safeDivI64
  simp

/-- Unwrap an `Option Int64` with a fallback value (demonstrates `Option` parameter). -/
@[export vl_unwrap_or_i64]
def unwrapOrI64 (opt : Option Int64) (fallback : Int64) : Int64 :=
  opt.getD fallback

theorem unwrapOrI64_none (fallback : Int64) : unwrapOrI64 none fallback = fallback := by
  rfl

/-- Withdraw `amount` from `balance`, returning `Except String Int64`. -/
@[export vl_checked_withdraw]
def checkedWithdraw (balance amount : Int64) : Except String Int64 :=
  if amount < 0 then
    Except.error "amount must be non-negative"
  else if amount > balance then
    Except.error "insufficient funds"
  else
    Except.ok (balance - amount)

theorem checkedWithdraw_ok_bounds (balance amount rem : Int64)
    (h : checkedWithdraw balance amount = Except.ok rem) :
    ¬(amount < 0) ∧ ¬(balance < amount) := by
  unfold checkedWithdraw at h
  split at h
  · cases h
  · rename_i hnotneg
    split at h
    · cases h
    · rename_i hnotgt
      exact ⟨hnotneg, hnotgt⟩

end VerifiedLedger
