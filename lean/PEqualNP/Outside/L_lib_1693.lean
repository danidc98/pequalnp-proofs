import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1693_aux

def fl {k : ℕ} (w : Fin k → Bool) (a : Fin k) : Fin k → Bool :=
  fun j => if j = a then !w j else w j

theorem fl_apply_ne {k : ℕ} (w : Fin k → Bool) {a j : Fin k} (h : j ≠ a) : fl w a j = w j := by
  simp [fl, h]

theorem fl_apply_self {k : ℕ} (w : Fin k → Bool) (a : Fin k) : fl w a a = !w a := by
  simp [fl]

theorem fl_ne {k : ℕ} (w : Fin k → Bool) (a : Fin k) : fl w a ≠ w := by
  intro h
  have h' := congrFun h a
  rw [fl_apply_self] at h'
  cases hw : w a <;> simp [hw] at h'

theorem fl_fl {k : ℕ} (w : Fin k → Bool) (a : Fin k) : fl (fl w a) a = w := by
  funext j
  by_cases h : j = a
  · subst h
    rw [fl_apply_self, fl_apply_self, Bool.not_not]
  · rw [fl_apply_ne _ h, fl_apply_ne _ h]

theorem hole3 {k n : ℕ} (hk : 1 ≤ k) (hn : n = 2 ^ k - 2) (code : Fin n → Fin k → Bool)
    (hinj : Function.Injective code) (x y z : Fin k → Bool)
    (hx : ∀ l, code l ≠ x) (hy : ∀ l, code l ≠ y) (hz : ∀ l, code l ≠ z) :
    x = y ∨ x = z ∨ y = z := by
  classical
  by_contra hne
  push Not at hne
  obtain ⟨hxy, hxz, hyz⟩ := hne
  have hSc : (Finset.univ.image code).card = n := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hxS : x ∉ Finset.univ.image code := by simp [hx]
  have hyS : y ∉ Finset.univ.image code := by simp [hy]
  have hzS : z ∉ Finset.univ.image code := by simp [hz]
  have h2 : y ∉ insert z (Finset.univ.image code) := by
    rw [Finset.mem_insert]; push Not; exact ⟨hyz, hyS⟩
  have h3 : x ∉ insert y (insert z (Finset.univ.image code)) := by
    rw [Finset.mem_insert, Finset.mem_insert]; push Not; exact ⟨hxy, hxz, hxS⟩
  have hcard : (insert x (insert y (insert z (Finset.univ.image code)))).card = n + 3 := by
    rw [Finset.card_insert_of_notMem h3, Finset.card_insert_of_notMem h2,
      Finset.card_insert_of_notMem hzS, hSc]
  have hle := Finset.card_le_univ (insert x (insert y (insert z (Finset.univ.image code))))
  rw [hcard] at hle
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hle
  have h2k : 2 ≤ 2 ^ k :=
    calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  generalize 2 ^ k = N at *
  omega

theorem key {k : ℕ} (r c : Fin k → Bool) (hrc : r ≠ c) (a b : Fin k) (h : fl r a = fl c b) :
    r a ≠ c a ∧ ∀ j, j ≠ a → j ≠ b → r j = c j := by
  refine ⟨?_, ?_⟩
  · by_cases hab : a = b
    · subst hab
      have hrc' : r = c :=
        calc r = fl (fl r a) a := (fl_fl r a).symm
        _ = fl (fl c a) a := by rw [h]
        _ = c := fl_fl c a
      exact absurd hrc' hrc
    · have h' := congrFun h a
      rw [fl_apply_self, fl_apply_ne _ hab] at h'
      intro e
      rw [e] at h'
      cases hc : c a <;> simp [hc] at h'
  · intro j hja hjb
    have h' := congrFun h j
    rwa [fl_apply_ne _ hja, fl_apply_ne _ hjb] at h'

end PEqualNP.Outside.L_lib_1693_aux

open PEqualNP.Outside.L_lib_1693_aux in
theorem PEqualNP.Outside.L_lib_1693 : (∀ (k : Nat), 3 ≤ k →
  let n := 2^k-2
  ∀ (code : Fin n → Fin k → Bool) (keep : Bool → Fin n → Finset (Fin k)),
    (∀ i l : Fin n, i ≠ l → ∃ j : Fin k,
      j ∈ keep false i ∧ j ∈ keep true l ∧ code i j ≠ code l j) →
    (∀ side i, k ≤ (keep side i).card + 1) ∧
    (Finset.univ.filter (fun i : Fin n =>
      (keep false i).card < k ∧ (keep true i).card < k)).card ≤ 2) := by
  intro k hk n code keep H
  classical
  have hk1 : 1 ≤ k := by omega
  have hinj : Function.Injective code := by
    intro i l hil
    by_contra hne
    obtain ⟨j, -, -, hj⟩ := H i l hne
    exact hj (congrFun hil j)
  have hole := hole3 (n := n) hk1 rfl code hinj

  have rowAvoid : ∀ i (w : Fin k → Bool), w ≠ code i → (∀ j ∈ keep false i, w j = code i j) →
      ∀ l, code l ≠ w := by
    intro i w hw hagree l hl
    by_cases hli : i = l
    · subst hli; exact hw hl.symm
    · obtain ⟨j, hj1, -, hj⟩ := H i l hli
      exact hj (by rw [hl]; exact (hagree j hj1).symm)
  have colAvoid : ∀ i (w : Fin k → Bool), w ≠ code i → (∀ j ∈ keep true i, w j = code i j) →
      ∀ l, code l ≠ w := by
    intro i w hw hagree l hl
    by_cases hli : l = i
    · subst hli; exact hw hl.symm
    · obtain ⟨j, -, hj2, hj⟩ := H l i hli
      exact hj (by rw [hl]; exact hagree j hj2)

  have part1 : ∀ side i, k ≤ (keep side i).card + 1 := by
    intro side i
    by_contra hs
    have hc : 1 < (keep side i)ᶜ.card := by
      rw [Finset.card_compl, Fintype.card_fin]; omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 hc
    rw [Finset.mem_compl] at ha hb
    have avoid : ∀ w : Fin k → Bool, w ≠ code i → (∀ j ∈ keep side i, w j = code i j) →
        ∀ l, code l ≠ w := by
      cases side
      · exact rowAvoid i
      · exact colAvoid i
    have agree : ∀ w : Fin k → Bool, (∀ j, j ≠ a → j ≠ b → w j = code i j) →
        ∀ j ∈ keep side i, w j = code i j := by
      intro w hw j hj
      exact hw j (fun e => ha (e ▸ hj)) (fun e => hb (e ▸ hj))
    have h1 := avoid (fl (code i) a) (fl_ne _ _) (agree _ (fun j hja _ => fl_apply_ne _ hja))
    have h2 := avoid (fl (code i) b) (fl_ne _ _) (agree _ (fun j _ hjb => fl_apply_ne _ hjb))
    have h3ne : fl (fl (code i) a) b ≠ code i := by
      intro e
      have e' := congrFun e a
      rw [fl_apply_ne _ hab, fl_apply_self] at e'
      cases hw : code i a <;> simp [hw] at e'
    have h3 := avoid (fl (fl (code i) a) b) h3ne
      (agree _ (fun j hja hjb => by rw [fl_apply_ne _ hjb, fl_apply_ne _ hja]))
    rcases hole _ _ _ h1 h2 h3 with e | e | e
    · have e' := congrFun e a
      rw [fl_apply_self, fl_apply_ne _ hab] at e'
      cases hw : code i a <;> simp [hw] at e'
    · have e' := congrFun e b
      rw [fl_apply_ne _ (Ne.symm hab), fl_apply_self, fl_apply_ne _ (Ne.symm hab)] at e'
      cases hw : code i b <;> simp [hw] at e'
    · have e' := congrFun e a
      rw [fl_apply_ne _ hab, fl_apply_ne _ hab, fl_apply_self] at e'
      cases hw : code i a <;> simp [hw] at e'
  refine ⟨part1, ?_⟩

  by_contra hD
  push Not at hD
  obtain ⟨i1, hi1, i2, hi2, i3, hi3, h12, h13, h23⟩ := Finset.two_lt_card.1 hD
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2 hi3
  have miss : ∀ s : Finset (Fin k), s.card < k → ∃ a, a ∉ s := by
    intro s hs
    by_contra h
    push Not at h
    rw [Finset.eq_univ_of_forall h, Finset.card_univ, Fintype.card_fin] at hs
    exact lt_irrefl _ hs
  obtain ⟨a1, ha1⟩ := miss _ hi1.1
  obtain ⟨b1, hb1⟩ := miss _ hi1.2
  obtain ⟨a2, ha2⟩ := miss _ hi2.1
  obtain ⟨b2, hb2⟩ := miss _ hi2.2
  obtain ⟨a3, ha3⟩ := miss _ hi3.1
  obtain ⟨b3, hb3⟩ := miss _ hi3.2
  have Ravoid : ∀ i a, a ∉ keep false i → ∀ l, code l ≠ fl (code i) a := fun i a ha =>
    rowAvoid i _ (fl_ne _ _) (fun j hj => fl_apply_ne _ (fun e => ha (e ▸ hj)))
  have Cavoid : ∀ i b, b ∉ keep true i → ∀ l, code l ≠ fl (code i) b := fun i b hb =>
    colAvoid i _ (fl_ne _ _) (fun j hj => fl_apply_ne _ (fun e => hb (e ▸ hj)))

  have cross : ∀ i i' a b, i ≠ i' → a ∉ keep false i → b ∉ keep true i' →
      fl (code i) a ≠ fl (code i') b := by
    intro i i' a b hii ha hb e
    obtain ⟨j, hj1, hj2, hj⟩ := H i i' hii
    have hja : j ≠ a := fun h => ha (h ▸ hj1)
    have hjb : j ≠ b := fun h => hb (h ▸ hj2)
    have e' := congrFun e j
    rw [fl_apply_ne _ hja, fl_apply_ne _ hjb] at e'
    exact hj e'
  have hC23 : fl (code i2) b2 = fl (code i3) b3 := by
    rcases hole _ _ _ (Ravoid i1 a1 ha1) (Cavoid i2 b2 hb2) (Cavoid i3 b3 hb3) with e | e | e
    · exact absurd e (cross _ _ _ _ h12 ha1 hb2)
    · exact absurd e (cross _ _ _ _ h13 ha1 hb3)
    · exact e
  have hC13 : fl (code i1) b1 = fl (code i3) b3 := by
    rcases hole _ _ _ (Ravoid i2 a2 ha2) (Cavoid i1 b1 hb1) (Cavoid i3 b3 hb3) with e | e | e
    · exact absurd e (cross _ _ _ _ (Ne.symm h12) ha2 hb1)
    · exact absurd e (cross _ _ _ _ h23 ha2 hb3)
    · exact e
  have hrc : fl (code i1) a1 ≠ fl (code i1) b1 := by
    rw [hC13, ← hC23]; exact cross _ _ _ _ h12 ha1 hb2
  have hR12 : fl (code i1) a1 = fl (code i2) a2 := by
    rcases hole _ _ _ (Cavoid i1 b1 hb1) (Ravoid i1 a1 ha1) (Ravoid i2 a2 ha2) with e | e | e
    · exact absurd e.symm hrc
    · exact absurd e.symm (cross _ _ _ _ (Ne.symm h12) ha2 hb1)
    · exact e
  have hR13 : fl (code i1) a1 = fl (code i3) a3 := by
    rcases hole _ _ _ (Cavoid i1 b1 hb1) (Ravoid i1 a1 ha1) (Ravoid i3 a3 ha3) with e | e | e
    · exact absurd e.symm hrc
    · exact absurd e.symm (cross _ _ _ _ (Ne.symm h13) ha3 hb1)
    · exact e

  set r := fl (code i1) a1 with hr
  set c := fl (code i1) b1 with hc
  have e1a : code i1 = fl r a1 := (fl_fl _ _).symm
  have e1b : code i1 = fl c b1 := (fl_fl _ _).symm
  have e2a : code i2 = fl r a2 := by rw [hR12, fl_fl]
  have e2b : code i2 = fl c b2 := by rw [hC13, ← hC23, fl_fl]
  have e3a : code i3 = fl r a3 := by rw [hR13, fl_fl]
  have e3b : code i3 = fl c b3 := by rw [hC13, fl_fl]
  have k1 := key r c hrc a1 b1 (e1a.symm.trans e1b)
  have k2 := key r c hrc a2 b2 (e2a.symm.trans e2b)
  have k3 := key r c hrc a3 b3 (e3a.symm.trans e3b)
  have h21 : a2 ≠ a1 := by
    intro e; apply h12; apply hinj; rw [e1a, e2a, e]
  have h31 : a3 ≠ a1 := by
    intro e; apply h13; apply hinj; rw [e1a, e3a, e]
  have hb2' : a2 = b1 := by
    by_contra hne; exact k2.1 (k1.2 a2 h21 hne)
  have hb3' : a3 = b1 := by
    by_contra hne; exact k3.1 (k1.2 a3 h31 hne)
  apply h23; apply hinj; rw [e2a, e3a, hb2', hb3']
