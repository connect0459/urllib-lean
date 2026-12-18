import Urllib.SearchParams

namespace Urllib.SearchParams

theorem unitsLE_refl : ∀ l : List Nat, unitsLE l l = true
  | [] => rfl
  | a :: as => by simp [unitsLE, unitsLE_refl as]

theorem unitsLE_total : ∀ a b : List Nat, (unitsLE a b || unitsLE b a) = true
  | [], _ => by simp [unitsLE]
  | _ :: _, [] => by simp [unitsLE]
  | a :: as, b :: bs => by
    have ih := unitsLE_total as bs
    simp only [unitsLE]
    by_cases h1 : a < b
    · simp [h1]
    · by_cases h2 : b < a
      · simp [h1, h2]
      · have : a = b := by omega
        subst this
        simpa using ih

theorem unitsLE_trans : ∀ a b c : List Nat, unitsLE a b = true → unitsLE b c = true → unitsLE a c = true
  | [], _, _, _, _ => by simp [unitsLE]
  | _ :: _, [], _, h, _ => by simp [unitsLE] at h
  | _ :: _, _ :: _, [], _, h => by simp [unitsLE] at h
  | a :: as, b :: bs, c :: cs, hab, hbc => by
    simp only [unitsLE] at *
    by_cases h1 : a < b
    · by_cases h2 : b < c
      · have : a < c := by omega
        simp [this]
      · by_cases h3 : b = c
        · subst h3; simp [h1]
        · simp [h2, h3] at hbc
    · by_cases h1' : a = b
      · subst h1'
        by_cases h2 : a < c
        · simp [h2]
        · by_cases h3 : a = c
          · subst h3
            simp at hab hbc ⊢
            exact unitsLE_trans _ _ _ hab hbc
          · simp [h2, h3] at hbc
      · simp [h1, h1'] at hab

theorem utf16LE_refl (a : String) : utf16LE a a = true := unitsLE_refl _

theorem utf16LE_total (a b : String) : (utf16LE a b || utf16LE b a) = true := unitsLE_total _ _

theorem utf16LE_trans (a b c : String) : utf16LE a b = true → utf16LE b c = true → utf16LE a c = true :=
  unitsLE_trans _ _ _

private def nameLE (a b : String × String) : Bool := utf16LE a.1 b.1

/-- Sorting only reorders the pairs. -/
theorem sort_perm (p : SearchParams) : p.sort.pairs.Perm p.pairs :=
  List.mergeSort_perm _ _

/-- The names of the sorted pairs are in UTF-16 code unit order. -/
theorem sort_sorted (p : SearchParams) :
    p.sort.pairs.Pairwise fun a b => utf16LE a.1 b.1 = true :=
  List.pairwise_mergeSort (le := nameLE) (fun _ _ _ => utf16LE_trans _ _ _) (fun a b => utf16LE_total a.1 b.1) _

/-- Pairs with equal names keep their relative order. -/
theorem sort_stable (p : SearchParams) (x y : String × String)
    (hname : x.1 = y.1) (h : [x, y].Sublist p.pairs) : [x, y].Sublist p.sort.pairs :=
  List.pair_sublist_mergeSort (le := nameLE) (fun _ _ _ => utf16LE_trans _ _ _)
    (fun a b => utf16LE_total a.1 b.1) (by simp [nameLE, hname, utf16LE_refl]) h

/-- Sorting twice equals sorting once. -/
theorem sort_idempotent (p : SearchParams) : p.sort.sort = p.sort := by
  unfold sort
  simp only [SearchParams.mk.injEq]
  exact List.mergeSort_of_pairwise (sort_sorted p)

end Urllib.SearchParams
