import OWF.BitGame

namespace OWF.BitGame

/-!
## Conditioning on a public bit position

Parsing an arbitrary suffix can produce the requested key even if the
suffix is not a canonical encoding. The counts below use all such suffixes
in both experiments and use canonical encodings only for a lower bound.
-/

private def suffixCount (m : Nat) (a : Bits) :=
  ((words m).filter (fun s => decide (fstB s = a))).length

private theorem suffix_lower {m : Nat} (a : Bits) (h : 2*a.length+1 ≤ m) :
    2^(m-(2*a.length+1)) ≤ suffixCount m a := by
  have he : ((words (m-(2*a.length+1))).map (joinB a)).length = 2^(m-(2*a.length+1)) := by
    rw [List.length_map,words_length]
  rw [← he]
  unfold suffixCount
  apply nodup_length_le_of_subset
  · unfold List.Nodup
    rw [List.pairwise_map]
    apply List.Pairwise.imp _ (words_nodup _)
    intro x y hxy eq
    exact hxy (by simpa using congrArg sndB eq)
  · intro s hs
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hs
    simp only [List.mem_filter, mem_words, joinB_length, fstB_joinB, decide_eq_true_eq,
      and_true]
    have := mem_words.mp hp
    omega

private theorem weighted (xs : List Bits) (a : Bits) (c : Nat) :
    (xs.map (fun s => if fstB s = a then c else 0)).sum =
      (xs.filter (fun s => decide (fstB s = a))).length * c := by
  induction xs with
  | nil => simp
  | cons s xs ih =>
    by_cases h : fstB s = a <;>
      simp [h,List.filter_cons,ih,Nat.add_mul,Nat.add_comm]

private theorem restrict_sum {n N : Nat} (hn : n ≤ N) (a : Bits)
    (F G : Bits → Nat)
    (h : ∀ x s : Bits, x.length = n → s.length = N-n →
      F (x ++ s) = if fstB s = a then G x else 0) :
    W N F = suffixCount (N-n) a * W n G := by
  have hs : W N F = W n (fun x => W (N-n) (fun s => F (x ++ s))) := by
    rw [← W_split,Nat.add_sub_of_le hn]
  rw [hs]
  have he : W n (fun x => W (N-n) (fun s => F (x ++ s))) =
      W n (fun x => suffixCount (N-n) a * G x) := by
    unfold W
    apply congrArg List.sum
    apply List.map_congr_left
    intro x hx
    rw [suffixCount, ← weighted]
    apply congrArg List.sum
    apply List.map_congr_left
    intro s hs'
    exact h x s (mem_words.mp hx) (mem_words.mp hs')
  rw [he]
  unfold W
  induction words n <;> simp [*, Nat.mul_add]

private def restrictEvent (a : Bits) (P : Event) : Event :=
  fun y b => if fstB y = a then P (sndB y) b else false

private theorem parse {f : Bits → Bits} {x s : Bits} {n N : Nat}
    (hlo : n^2 ≤ N) (hhi : N < (n+1)^2)
    (hx : x.length = n) (hs : s.length = N-n) :
    publicView f (x ++ s) = joinB (fstB s) (view f (Keys.index n (fstB s)) x) ∧
      secret (x ++ s) = bit (x ++ s) (Keys.index n (fstB s)) := by
  have hn : n ≤ N := Nat.le_trans (Nat.le_pow (by decide)) hlo
  have hz : (x ++ s).length = N := by rw [List.length_append,hx,hs,Nat.add_sub_of_le hn]
  have ht : (x ++ s).take n = x := by rw [← hx,List.take_left]
  have hd : (x ++ s).drop n = s := by rw [← hx,List.drop_left]
  simp only [publicView,Keys.packed,secret,hz,Amp.base_eq 0 n N hlo hhi,ht,hd,family,hx,
    and_self]

private theorem actual_at {f : Bits → Bits} {n N i : Nat}
    (hlo : n^2 ≤ N) (hhi : N < (n+1)^2) (hi : i < n) (P : Event) :
    actual (publicView f) secret N (restrictEvent (codeAt i) P) =
      suffixCount (N-n) (codeAt i) * actual (view f i) (fun x => bit x i) n P := by
  apply restrict_sum (Nat.le_trans (Nat.le_pow (by decide)) hlo)
  intro x s hx hs
  obtain ⟨hv,hl⟩ := parse (f := f) hlo hhi hx hs
  by_cases he : fstB s = codeAt i
  · have hb : bit (x ++ s) i = bit x i := by
      simp only [bit, List.getElem?_append_left (show i < x.length by omega)]
    simp only [restrictEvent,hv,hl,fstB_joinB,sndB_joinB,he,Keys.index_code i n (by omega),
      hb,↓reduceIte]
  · simp [restrictEvent,hv,he]

private theorem pretend_at {f : Bits → Bits} {n N i : Nat}
    (hlo : n^2 ≤ N) (hhi : N < (n+1)^2) (hi : i < n) (A : Test) (b : Nat) (P : Event) :
    pretend (publicView f) N b (fun y r => A (unary N,y,r)) (restrictEvent (codeAt i) P) =
      suffixCount (N-n) (codeAt i) * pretend (view f i) n b (nextBit A N) P := by
  apply restrict_sum (Nat.le_trans (Nat.le_pow (by decide)) hlo)
  intro x s hx hs
  have hv := (parse (f := f) hlo hhi hx hs).1
  by_cases he : fstB s = codeAt i
  · have hlen : (sndB (view f i x)).length = i := by
      rw [view,sndB_joinB,List.length_take,Nat.min_eq_left (by omega)]
    simp only [restrictEvent,hv,fstB_joinB,sndB_joinB,he,Keys.index_code i n (by omega),
      nextBit,hlen,↓reduceIte]
  · simp [restrictEvent,hv,he,W_const]

private theorem price {n N i : Nat} (hn : 8 ≤ n) (hlo : n^2 ≤ N) (hi : i < n) :
    n^2 * 2^N ≤ N^4 * suffixCount (N-n) (codeAt i) * 2^n := by
  let a := codeAt i
  have hcode : 2^a.length ≤ n := Nat.le_trans (Keys.codeAt_size i) hi
  have hlen : a.length < n := Nat.lt_of_lt_of_le Nat.lt_two_pow_self hcode
  have hbound : 8*n ≤ N := by
    rw [Nat.pow_two] at hlo
    exact Nat.le_trans (Nat.mul_le_mul_right n hn) hlo
  have hfit : 2*a.length+1 ≤ N-n := by omega
  have hkey : n^2 * 2^(2*a.length+1) ≤ N^4 := by
    rw [Nat.pow_succ 2, Nat.mul_comm 2 a.length, Nat.pow_mul]
    have hpow : (2^a.length)^2 ≤ N := Nat.le_trans (Nat.pow_le_pow_left hcode 2) hlo
    calc
      _ ≤ N * (N * N) := Nat.mul_le_mul hlo (Nat.mul_le_mul hpow (by omega))
      _ = N^3 := by rw [Nat.pow_succ, Nat.pow_two, Nat.mul_assoc]
      _ ≤ N^4 := Nat.pow_le_pow_right (by omega) (by decide)
  let pad := N-n-(2*a.length+1)
  have hs : 2^N = 2^(2*a.length+1) * 2^pad * 2^n := by
    rw [← Nat.pow_add,← Nat.pow_add]
    have he : 2*a.length+1 + pad + n = N := by unfold pad; omega
    rw [he]
  rw [hs,← Nat.mul_assoc,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hkey (suffix_lower a hfit))

private theorem rescale {X Y n N C b : Nat} (hn : 0 < n) (hN : 0 < N)
    (hc : n^2 * 2^N ≤ N^4 * C * 2^n)
    (h : N^4 * (C * X * 2^b) ≤ N^4 * (C * Y) + 2^N * 2^b) :
    n^2 * (X * 2^b) ≤ n^2 * Y + 2^n * 2^b := by
  have hp : 0 < N^4 * C := by
    by_cases hz : C = 0
    · rw [hz,Nat.mul_zero,Nat.zero_mul] at hc
      exact False.elim (Nat.not_le_of_gt
        (Nat.mul_pos (Nat.pow_pos hn) (Nat.pow_pos (by decide))) hc)
    · exact Nat.mul_pos (Nat.pow_pos hN) (by omega)
  apply Nat.le_of_mul_le_mul_left _ hp
  calc
    _ = n^2 * (N^4 * (C * X * 2^b)) := by ac_rfl
    _ ≤ n^2 * (N^4 * (C * Y) + 2^N * 2^b) := Nat.mul_le_mul_left _ h
    _ = N^4 * C * (n^2 * Y) + (n^2 * 2^N) * 2^b := by
      rw [Nat.mul_add]
      ac_rfl
    _ ≤ N^4 * C * (n^2 * Y) + (N^4 * C * 2^n) * 2^b :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ hc) _
    _ = _ := by rw [Nat.mul_add, Nat.mul_assoc (N^4*C) (2^n)]

/-- Restrict the event to one public header. The simulator's random tape
length is unchanged, and the conditioning loss is absorbed by N^4. -/
theorem transfer_bits {f : Bits → Bits} {A : Test} {b n N i : Nat} (hn : 8 ≤ n)
    (hlo : n^2 ≤ N) (hhi : N < (n+1)^2) (hi : i < n)
    (hc : close (publicView f) secret N b (fun y r => A (unary N,y,r)) (N^4)) :
    close (view f i) (fun x => bit x i) n b (nextBit A N) (n^2) := by
  intro P
  have hh := hc (restrictEvent (codeAt i) P)
  rw [actual_at hlo hhi hi, pretend_at hlo hhi hi] at hh
  have hN : 0 < N := Nat.lt_of_lt_of_le (Nat.pow_pos (by omega)) hlo
  exact rescale (by omega) hN (price hn hlo hi) hh

theorem transfer {f : Bits → Bits} {A : Test} {l n N i : Nat} (hn : 8 ≤ n)
    (hlo : n^2 ≤ N) (hhi : N < (n+1)^2) (hi : i < n)
    (hc : close (publicView f) secret N (coins l N) (fun y r => A (unary N,y,r)) (N^4)) :
    close (view f i) (fun x => bit x i) n (coins l N) (nextBit A N) (n^2) :=
  transfer_bits hn hlo hhi hi hc

end OWF.BitGame
