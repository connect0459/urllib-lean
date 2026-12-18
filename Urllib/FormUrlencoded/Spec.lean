import Urllib.FormUrlencoded
import Urllib.PercentEncoding.Spec

namespace Urllib.FormUrlencoded

open Urllib.PercentEncoding

/-- The UTF-8 bytes of a string, as a list. -/
def bytesOf (s : String) : List UInt8 := s.toUTF8.data.toList

theorem bytesOf_eq (s : String) : bytesOf s = s.toList.flatMap String.utf8EncodeChar := by
  unfold bytesOf
  rw [← utf8_data_toList, String.ofList_toList]

theorem bytesOf_append (a b : String) : bytesOf (a ++ b) = bytesOf a ++ bytesOf b := by
  simp [bytesOf_eq, String.toList_append, List.flatMap_append]

theorem bytesOf_intercalate (l : List String) :
    bytesOf ("&".intercalate l) = [0x26].intercalate (l.map bytesOf) := by
  induction l with
  | nil => simp [bytesOf_eq, String.intercalate_nil]
  | cons a l ih =>
    cases l with
    | nil => simp [String.intercalate_singleton]
    | cons b l =>
      rw [String.intercalate_cons_cons, bytesOf_append, bytesOf_append]
      rw [List.map_cons, List.map_cons, List.intercalate_cons_cons]
      rw [List.map_cons] at ih
      have hamp : bytesOf "&" = [38] := by decide
      rw [ih, hamp]

/-- The bytes that one code point contributes to a serialized name or value. -/
def componentBytes (c : Char) : List UInt8 :=
  (if c == ' ' then ['+'] else utf8PercentEncodeCodePointChars .formUrlencoded c).flatMap String.utf8EncodeChar

theorem bytesOf_serializeComponent (t : String) :
    bytesOf (serializeComponent t) = t.toList.flatMap componentBytes := by
  unfold serializeComponent componentBytes
  rw [bytesOf_eq, String.toList_ofList, List.flatMap_assoc]

theorem utf8EncodeChar_cases (c : Char) :
    ∀ b ∈ String.utf8EncodeChar c, (c.toNat < 128 ∧ b.toNat = c.toNat) ∨ (128 ≤ c.toNat ∧ 128 ≤ b.toNat) := by
  intro b hb
  have hc : c.toNat = c.val.toNat := rfl
  unfold String.utf8EncodeChar at hb
  dsimp only at hb
  split at hb
  · simp only [List.mem_singleton] at hb
    subst hb
    left
    refine ⟨by omega, ?_⟩
    simp; omega
  · split at hb
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      right
      refine ⟨by omega, ?_⟩
      rcases hb with rfl | rfl <;> simp <;> omega
    · split at hb
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        right
        refine ⟨by omega, ?_⟩
        rcases hb with rfl | rfl | rfl <;> simp <;> omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        right
        refine ⟨by omega, ?_⟩
        rcases hb with rfl | rfl | rfl | rfl <;> simp <;> omega

theorem escapeChars_ascii (b : UInt8) :
    ∀ x ∈ percentEncodeByteChars b, x.toNat < 128 ∧ x.toNat ≠ 0x26 ∧ x.toNat ≠ 0x2B ∧ x.toNat ≠ 0x3D := by
  obtain ⟨hi, lo, hhi, hlo, hform⟩ := percentEncodeByteChars_form b
  have key : ∀ n, n < 16 →
      (hexDigit n).toNat < 128 ∧ (hexDigit n).toNat ≠ 0x26 ∧ (hexDigit n).toNat ≠ 0x2B ∧ (hexDigit n).toNat ≠ 0x3D := by
    decide
  intro x hx
  rw [hform] at hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · decide
  · exact key hi hhi
  · exact key lo hlo

private theorem byte_ne (b : UInt8) (n : Nat) (h : b.toNat ≠ n) (hn : n < 256) : b ≠ UInt8.ofNat n := by
  intro e
  apply h
  rw [e]
  simp
  omega

private theorem char_of_toNat (c : Char) (n : Nat) (h : c.toNat = n) : c = Char.ofNat n := by
  rw [← h, Char.ofNat_toNat]

theorem componentBytes_props (c : Char) :
    ∀ b ∈ componentBytes c, (b ≠ 0x26 ∧ b ≠ 0x3D) ∧ (c ≠ ' ' → b ≠ 0x2B) := by
  intro b hb
  unfold componentBytes at hb
  by_cases hs : c = ' '
  · subst hs
    have : (['+'].flatMap String.utf8EncodeChar) = [43] := by decide
    simp only [beq_self_eq_true, ite_true, this, List.mem_singleton] at hb
    subst hb
    exact ⟨⟨by decide, by decide⟩, fun h => absurd rfl h⟩
  · have hb' : (c == ' ') = false := by simpa using hs
    simp only [hb', Bool.false_eq_true, ite_false] at hb
    unfold utf8PercentEncodeCodePointChars at hb
    by_cases hc : EncodeSet.formUrlencoded.contains c = true
    · simp only [hc, ite_true] at hb
      obtain ⟨ch, hch, hbch⟩ := List.mem_flatMap.mp hb
      obtain ⟨byte, _, hch'⟩ := List.mem_flatMap.mp hch
      obtain ⟨h1, h2, h3, h4⟩ := escapeChars_ascii byte ch hch'
      rcases utf8EncodeChar_cases ch b hbch with ⟨_, hbn⟩ | ⟨hch128, _⟩
      · exact ⟨⟨byte_ne b 38 (by omega) (by omega), byte_ne b 61 (by omega) (by omega)⟩, fun _ => byte_ne b 43 (by omega) (by omega)⟩
      · omega
    · have hc' : EncodeSet.formUrlencoded.contains c = false := by simpa using hc
      simp only [hc', Bool.false_eq_true, ite_false, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hb
      rcases utf8EncodeChar_cases c b hb with ⟨_, hbn⟩ | ⟨_, hbn⟩
      · have n1 : c.toNat ≠ 0x26 := fun e => by
          rw [char_of_toNat c _ e] at hc'; revert hc'; decide
        have n2 : c.toNat ≠ 0x2B := fun e => by
          rw [char_of_toNat c _ e] at hc'; revert hc'; decide
        have n3 : c.toNat ≠ 0x3D := fun e => by
          rw [char_of_toNat c _ e] at hc'; revert hc'; decide
        exact ⟨⟨byte_ne b 38 (by omega) (by omega), byte_ne b 61 (by omega) (by omega)⟩, fun _ => byte_ne b 43 (by omega) (by omega)⟩
      · exact ⟨⟨byte_ne b 38 (by omega) (by omega), byte_ne b 61 (by omega) (by omega)⟩, fun _ => byte_ne b 43 (by omega) (by omega)⟩

theorem plusToSpace_append (a b : List UInt8) : plusToSpace (a ++ b) = plusToSpace a ++ plusToSpace b := by
  simp [plusToSpace]

theorem plusToSpace_of_noPlus : ∀ l : List UInt8, (∀ b ∈ l, b ≠ 0x2B) → plusToSpace l = l := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons b l ih =>
    intro h
    have hb : b ≠ 0x2B := h b (by simp)
    simp only [plusToSpace, List.map_cons] at *
    have hf : (b == 0x2B) = false := by simpa using hb
    rw [hf]
    congr 1
    exact ih (fun x hx => h x (by simp [hx]))

private theorem decodeBytes_componentBytes (c : Char) (rest : List UInt8) :
    decodeBytes (plusToSpace (componentBytes c) ++ rest) = String.utf8EncodeChar c ++ decodeBytes rest := by
  by_cases hs : c = ' '
  · subst hs
    have h1 : componentBytes ' ' = [0x2B] := by decide
    have h2 : String.utf8EncodeChar ' ' = [0x20] := by decide
    rw [h1, h2]
    have : plusToSpace [0x2B] = [0x20] := by decide
    rw [this]
    exact decodeBytes_nonPercent 0x20 rest (by decide)
  · rw [plusToSpace_of_noPlus _ (fun b hb => (componentBytes_props c b hb).2 hs)]
    unfold componentBytes
    have hb' : (c == ' ') = false := by simpa using hs
    simp only [hb', Bool.false_eq_true, ite_false]
    exact decode_codePoint .formUrlencoded c rest (by
      by_cases h : c = '%'
      · left; subst h; decide
      · right; exact h)

theorem decodeBytes_plusToSpace_flatMap : ∀ cs : List Char,
    decodeBytes (plusToSpace (cs.flatMap componentBytes)) = cs.flatMap String.utf8EncodeChar := by
  intro cs
  induction cs with
  | nil => simp [plusToSpace, decodeBytes]
  | cons c cs ih =>
    rw [List.flatMap_cons, plusToSpace_append, decodeBytes_componentBytes, ih, List.flatMap_cons]

theorem decodeComponent_serializeComponent (t : String) :
    decodeComponent (bytesOf (serializeComponent t)) = t := by
  unfold decodeComponent PercentEncoding.percentDecode PercentEncoding.utf8DecodeWithoutBom
  rw [bytesOf_serializeComponent]
  rw [decodeBytes_plusToSpace_flatMap, decodeUtf8Loop_flatMap]
  simp

theorem bytesOf_serializeComponent_clean (t : String) : ∀ b ∈ bytesOf (serializeComponent t), b ≠ 0x26 ∧ b ≠ 0x3D := by
  intro b hb
  rw [bytesOf_serializeComponent] at hb
  obtain ⟨c, _, hc⟩ := List.mem_flatMap.mp hb
  exact (componentBytes_props c b hc).1

theorem span_loop (p : UInt8 → Bool) : ∀ (xs acc ys : List UInt8) (y : UInt8),
    (∀ x ∈ xs, p x = true) → p y = false →
      List.span.loop p (xs ++ y :: ys) acc = (acc.reverse ++ xs, y :: ys) := by
  intro xs
  induction xs with
  | nil => intro acc ys y _ hy; simp [List.span.loop, hy]
  | cons x xs ih =>
    intro acc ys y h hy
    have hx := h x (by simp)
    rw [List.cons_append, List.span.loop, hx]
    dsimp only
    rw [ih (x :: acc) ys y
      (fun z hz => h z (by simp [hz])) hy]
    simp

theorem span_append_cons (p : UInt8 → Bool) (xs ys : List UInt8) (y : UInt8)
    (h : ∀ x ∈ xs, p x = true) (hy : p y = false) : (xs ++ y :: ys).span p = (xs, y :: ys) := by
  unfold List.span
  rw [span_loop p xs [] ys y h hy]
  simp

theorem parseSequence_serialize (n v : String) :
    parseSequence (bytesOf (serializeComponent n) ++ 0x3D :: bytesOf (serializeComponent v)) = (n, v) := by
  unfold parseSequence
  rw [span_append_cons (fun b => b != 0x3D) _ _ _ (fun x hx => by simpa using (bytesOf_serializeComponent_clean n x hx).2) (by decide)]
  simp [decodeComponent_serializeComponent]

/-- The bytes of one serialized `name=value` pair. -/
def pairBytes (pair : String × String) : List UInt8 :=
  bytesOf (serializeComponent pair.1) ++ 0x3D :: bytesOf (serializeComponent pair.2)

theorem bytesOf_serialize (pairs : Pairs) :
    bytesOf (serialize pairs) = [0x26].intercalate (pairs.map pairBytes) := by
  unfold serialize
  rw [bytesOf_intercalate, List.map_map]
  congr 1
  apply List.map_congr_left
  intro pair _
  obtain ⟨n, v⟩ := pair
  have heq : bytesOf "=" = [0x3D] := by decide
  simp [pairBytes, Function.comp, bytesOf_append, heq]

theorem pairBytes_clean (pair : String × String) : ∀ b ∈ pairBytes pair, b ≠ 0x26 := by
  intro b hb
  unfold pairBytes at hb
  simp only [List.mem_append, List.mem_cons] at hb
  rcases hb with h | h | h
  · exact (bytesOf_serializeComponent_clean _ b h).1
  · rw [h]; decide
  · exact (bytesOf_serializeComponent_clean _ b h).1

theorem pairBytes_ne_nil (pair : String × String) : pairBytes pair ≠ [] := by
  simp [pairBytes]

/-- Parsing inverts serializing: every list of name-value pairs survives a round trip, whatever code points it contains. -/
theorem parse_serialize (pairs : Pairs) : parse (serialize pairs) = pairs := by
  unfold parse parseBytes
  have hdata : (serialize pairs).toUTF8.data.toList = [0x26].intercalate (pairs.map pairBytes) :=
    bytesOf_serialize pairs
  rw [hdata]
  cases pairs with
  | nil => simp [List.splitOn_nil]
  | cons p ps =>
    rw [List.splitOn_intercalate 0x26 (by
        intro l hl hmem
        obtain ⟨q, _, rfl⟩ := List.mem_map.mp hl
        exact pairBytes_clean q 0x26 hmem rfl) (by simp)]
    rw [List.filter_eq_self.mpr (by
      intro l hl
      obtain ⟨q, _, rfl⟩ := List.mem_map.mp hl
      simpa using pairBytes_ne_nil q)]
    rw [List.map_map]
    refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
    intro pair _
    obtain ⟨n, v⟩ := pair
    exact parseSequence_serialize n v

end Urllib.FormUrlencoded
