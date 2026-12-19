import Target

private def reach7704 {n : ℕ} (r : Fin n × Fin n → ℝ) : ℕ → Fin n → Fin n → Prop
  | 0, u, v => u = v
  | k + 1, u, v => ∃ w, 0 < r (u, w) ∧ reach7704 r k w v

private lemma reach7704_of_reflTransGen {n : ℕ} (r : Fin n × Fin n → ℝ) {u v : Fin n}
    (h : Relation.ReflTransGen (fun a b => 0 < r (a, b)) u v) :
    ∃ k, reach7704 r k u v := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, rfl⟩
  | head hab _ ih =>
    rcases ih with ⟨k, hk⟩
    exact ⟨k + 1, _, hab, hk⟩

private lemma exists_arborescence7704 {n : ℕ} (r : Fin n × Fin n → ℝ)
    (hconn : ∀ x y : Fin n, Relation.ReflTransGen (fun a b => 0 < r (a, b)) x y)
    (root : Fin n) :
    ∃ parent : Fin n → Fin n,
      parent root = root ∧
      (∀ v, v ≠ root → 0 < r (v, parent v)) ∧
      (∀ v, ∃ steps : ℕ, parent^[steps] v = root) := by
  classical
  have hex : ∀ v : Fin n, ∃ k, reach7704 r k v root :=
    fun v => reach7704_of_reflTransGen r (hconn v root)
  let dist : Fin n → ℕ := fun v => Nat.find (hex v)
  have hdist_zero : ∀ v, dist v = 0 ↔ v = root := by
    intro v
    constructor
    · intro h0
      have hspec : reach7704 r (dist v) v root := Nat.find_spec (hex v)
      rw [h0] at hspec
      exact hspec
    · intro hv
      subst hv
      exact Nat.eq_zero_of_le_zero (Nat.find_min' (hex v) rfl)
  have hstep : ∀ v, v ≠ root → ∃ w, 0 < r (v, w) ∧ dist w < dist v := by
    intro v hv
    have hpos : 0 < dist v := Nat.pos_of_ne_zero (fun h0 => hv ((hdist_zero v).mp h0))
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
    have hspec : reach7704 r (dist v) v root := Nat.find_spec (hex v)
    rw [hm] at hspec
    rcases hspec with ⟨w, hrw, hreach⟩
    have hle : dist w ≤ m := Nat.find_min' (hex w) hreach
    exact ⟨w, hrw, by omega⟩
  let parent : Fin n → Fin n := fun v =>
    if hv : v = root then root else Classical.choose (hstep v hv)
  refine ⟨parent, ?_, ?_, ?_⟩
  · simp [parent]
  · intro v hv
    simp only [parent, hv, ↓reduceDIte]
    exact (Classical.choose_spec (hstep v hv)).1
  · intro v
    suffices ∀ d : ℕ, ∀ u : Fin n, dist u ≤ d → ∃ steps : ℕ, parent^[steps] u = root from
      this (dist v) v le_rfl
    intro d
    induction d with
    | zero =>
      intro u hu
      have hu0 : dist u = 0 := Nat.eq_zero_of_le_zero hu
      exact ⟨0, (hdist_zero u).mp hu0⟩
    | succ d ih =>
      intro u hu
      by_cases huroot : u = root
      · exact ⟨0, huroot⟩
      · have hlt : dist (parent u) < dist u := by
          simp only [parent, huroot, ↓reduceDIte]
          exact (Classical.choose_spec (hstep u huroot)).2
        obtain ⟨steps, hsteps⟩ := ih (parent u) (by omega)
        exact ⟨steps + 1, by rw [Function.iterate_succ_apply]; exact hsteps⟩

private def isArb7704 {n : ℕ} (r : Fin n × Fin n → ℝ) (root : Fin n)
    (parent : Fin n → Fin n) : Prop :=
  parent root = root ∧
  (∀ v, v ≠ root → 0 < r (v, parent v)) ∧
  (∀ v, ∃ steps : ℕ, parent^[steps] v = root)

private noncomputable def treeWeight7704 {n : ℕ} (r : Fin n × Fin n → ℝ) (root : Fin n) : ℝ := by
  classical
  exact Finset.sum
    (Finset.univ.filter (fun parent : Fin n → Fin n => isArb7704 r root parent))
    (fun parent => Finset.prod (Finset.univ.erase root) (fun v => r (v, parent v)))

private lemma treeWeight7704_pos {n : ℕ} (r : Fin n × Fin n → ℝ)
    (hconn : ∀ x y : Fin n, Relation.ReflTransGen (fun a b => 0 < r (a, b)) x y)
    (root : Fin n) : 0 < treeWeight7704 r root := by
  classical
  unfold treeWeight7704
  obtain ⟨p0, hp0⟩ := exists_arborescence7704 r hconn root
  refine Finset.sum_pos' (fun p hp => ?_) ⟨p0, ?_, ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact Finset.prod_nonneg (fun v hv => le_of_lt (hp.2.1 v (Finset.ne_of_mem_erase hv)))
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hp0
  · exact Finset.prod_pos (fun v hv => hp0.2.1 v (Finset.ne_of_mem_erase hv))

private lemma arb_no_self_cycle7704 {n : ℕ} {r : Fin n × Fin n → ℝ} {root : Fin n}
    {p : Fin n → Fin n} (hp : isArb7704 r root p) {v : Fin n} (hv : v ≠ root)
    {k : ℕ} (hk : 0 < k) : p^[k] v ≠ v := by
  classical
  intro hcyc
  obtain ⟨m, hm⟩ := hp.2.2 v
  have hmod : ∀ t : ℕ, p^[t] v = p^[t % k] v := by
    intro t
    have hdiv := Nat.div_add_mod t k
    conv_lhs => rw [← hdiv]
    induction (t / k) with
    | zero => simp
    | succ q ih =>
      have : k * (q + 1) + t % k = (k * q + t % k) + k := by ring
      rw [this, Function.iterate_add_apply, hcyc, ih]
  have hroot_eq : p^[m % k] v = root := by
    rw [← hmod m, hm]
  have hfix : ∀ t : ℕ, p^[t] root = root := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih => rw [Function.iterate_succ_apply', ih, hp.1]
  have hge : k - m % k + m % k = k := Nat.sub_add_cancel (le_of_lt (Nat.mod_lt m hk))
  have hvroot : v = root := by
    calc v = p^[k] v := hcyc.symm
      _ = p^[k - m % k + m % k] v := by rw [hge]
      _ = p^[k - m % k] (p^[m % k] v) := Function.iterate_add_apply p (k - m % k) (m % k) v
      _ = p^[k - m % k] root := by rw [hroot_eq]
      _ = root := hfix (k - m % k)
  exact hv hvroot

private lemma treeWeight7704_balance {n : ℕ} (r : Fin n × Fin n → ℝ)
    (hr : ∀ e, 0 ≤ r e) (v : Fin n) :
    Finset.sum Finset.univ (fun u : Fin n => r (v, u) * treeWeight7704 r v) =
    Finset.sum Finset.univ (fun u : Fin n => r (u, v) * treeWeight7704 r u) := by
  classical
  have hsplit_l : Finset.sum Finset.univ (fun u : Fin n => r (v, u) * treeWeight7704 r v) =
      r (v, v) * treeWeight7704 r v +
      Finset.sum (Finset.univ.erase v) (fun u : Fin n => r (v, u) * treeWeight7704 r v) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
  have hsplit_r : Finset.sum Finset.univ (fun u : Fin n => r (u, v) * treeWeight7704 r u) =
      r (v, v) * treeWeight7704 r v +
      Finset.sum (Finset.univ.erase v) (fun u : Fin n => r (u, v) * treeWeight7704 r u) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
  rw [hsplit_l, hsplit_r]
  congr 1
  -- Rewrite both sides as sums over Finset of pairs (u, p) with u ≠ v, 0 < edge, p ∈ Arb
  let S_L : Finset (Fin n × (Fin n → Fin n)) :=
    Finset.univ.filter (fun up => up.1 ≠ v ∧ 0 < r (v, up.1) ∧ isArb7704 r v up.2)
  let S_R : Finset (Fin n × (Fin n → Fin n)) :=
    Finset.univ.filter (fun wq => wq.1 ≠ v ∧ 0 < r (wq.1, v) ∧ isArb7704 r wq.1 wq.2)
  have hL : Finset.sum (Finset.univ.erase v) (fun u : Fin n => r (v, u) * treeWeight7704 r v) =
      Finset.sum S_L (fun up => r (v, up.1) *
        Finset.prod (Finset.univ.erase v) (fun x => r (x, up.2 x))) := by
    have h1 : ∀ u ∈ Finset.univ.erase v, r (v, u) * treeWeight7704 r v =
        if 0 < r (v, u) then
          Finset.sum (Finset.univ.filter (fun p => isArb7704 r v p))
            (fun p => r (v, u) * Finset.prod (Finset.univ.erase v) (fun x => r (x, p x)))
        else 0 := by
      intro u _
      split_ifs with hpos
      · unfold treeWeight7704; rw [Finset.mul_sum]
      · have h0 : r (v, u) = 0 := le_antisymm (not_lt.mp hpos) (hr (v, u))
        rw [h0, zero_mul]
    rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]
    rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun a _ => (a.1, a.2)) ?_ ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
        and_true, true_and] at ha
      simp only [S_L, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨ha.1.1, ha.1.2, ha.2⟩
    · intro a1 _ a2 _ h
      cases a1; cases a2; simp only [Prod.mk.injEq] at h; rcases h with ⟨h1, h2⟩; subst h1; subst h2; rfl
    · intro up hup
      simp only [S_L, Finset.mem_filter, Finset.mem_univ, true_and] at hup
      refine ⟨⟨up.1, up.2⟩, ?_, rfl⟩
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
        and_true, true_and]
      exact ⟨⟨hup.1, hup.2.1⟩, hup.2.2⟩
    · intro _ _; rfl
  have hR : Finset.sum (Finset.univ.erase v) (fun u : Fin n => r (u, v) * treeWeight7704 r u) =
      Finset.sum S_R (fun wq => r (wq.1, v) *
        Finset.prod (Finset.univ.erase wq.1) (fun x => r (x, wq.2 x))) := by
    have h1 : ∀ u ∈ Finset.univ.erase v, r (u, v) * treeWeight7704 r u =
        if 0 < r (u, v) then
          Finset.sum (Finset.univ.filter (fun q => isArb7704 r u q))
            (fun q => r (u, v) * Finset.prod (Finset.univ.erase u) (fun x => r (x, q x)))
        else 0 := by
      intro u _
      split_ifs with hpos
      · unfold treeWeight7704; rw [Finset.mul_sum]
      · have h0 : r (u, v) = 0 := le_antisymm (not_lt.mp hpos) (hr (u, v))
        rw [h0, zero_mul]
    rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]
    rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun a _ => (a.1, a.2)) ?_ ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
        and_true, true_and] at ha
      simp only [S_R, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨ha.1.1, ha.1.2, ha.2⟩
    · intro a1 _ a2 _ h
      cases a1; cases a2; simp only [Prod.mk.injEq] at h; rcases h with ⟨h1, h2⟩; subst h1; subst h2; rfl
    · intro wq hwq
      simp only [S_R, Finset.mem_filter, Finset.mem_univ, true_and] at hwq
      refine ⟨⟨wq.1, wq.2⟩, ?_, rfl⟩
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
        and_true, true_and]
      exact ⟨⟨hwq.1, hwq.2.1⟩, hwq.2.2⟩
    · intro _ _; rfl
  rw [hL, hR]
  -- Define forward map phi : S_L -> S_R and backward map psi : S_R -> S_L
  let phi : Fin n × (Fin n → Fin n) → Fin n × (Fin n → Fin n) := fun up =>
    if h : ∃ k : ℕ, up.2^[k] up.1 = v then
      let k := Nat.find h
      let w := up.2^[k - 1] up.1
      (w, fun x => if x = w then w else if x = v then up.1 else up.2 x)
    else up
  let psi : Fin n × (Fin n → Fin n) → Fin n × (Fin n → Fin n) := fun wq =>
    (wq.2 v, fun x => if x = v then v else if x = wq.1 then v else wq.2 x)
  have hphi_mem : ∀ up ∈ S_L, phi up ∈ S_R := by
    intro ⟨u, p⟩ hup
    simp only [S_L, Finset.mem_filter, Finset.mem_univ, true_and] at hup
    rcases hup with ⟨huv, hru, hp⟩
    have hex : ∃ k : ℕ, p^[k] u = v := hp.2.2 u
    have hphi_eq : phi (u, p) =
        (p^[Nat.find hex - 1] u,
          fun x => if x = p^[Nat.find hex - 1] u then p^[Nat.find hex - 1] u
            else if x = v then u else p x) := by
      simp [phi, hex]
    rw [hphi_eq]
    set k := Nat.find hex
    set w := p^[k - 1] u
    set q : Fin n → Fin n := fun x => if x = w then w else if x = v then u else p x
    have hk_pos : 0 < k := by
      by_contra h0
      have hk0 : k = 0 := Nat.eq_zero_of_not_pos h0
      have hspec : p^[k] u = v := Nat.find_spec hex
      rw [hk0] at hspec
      exact huv hspec
    have hw_ne_v : w ≠ v := by
      have hlt : k - 1 < k := Nat.sub_lt hk_pos Nat.one_pos
      exact Nat.find_min hex hlt
    have hpw : p w = v := by
      have hspec : p^[k] u = v := Nat.find_spec hex
      have h1 : k - 1 + 1 = k := Nat.sub_add_cancel hk_pos
      rw [← h1, Function.iterate_succ_apply'] at hspec
      exact hspec
    have hrwv : 0 < r (w, v) := by
      rw [← hpw]
      exact hp.2.1 w hw_ne_v
    -- Helper: for any t < k, p^[t] u != v and for t < k - 1, p^[t] u != w
    have hpath_ne_v : ∀ t, t < k → p^[t] u ≠ v := fun t ht => Nat.find_min hex ht
    have hpath_ne_w : ∀ t, t < k - 1 → p^[t] u ≠ w := by
      intro t ht htw
      have hsucc : p^[t + 1] u = v := by
        rw [Function.iterate_succ_apply', htw, hpw]
      exact Nat.find_min hex (by omega) hsucc
    have hq_path : ∀ t, t ≤ k - 1 → q^[t] u = p^[t] u := by
      intro t
      induction t with
      | zero => intro _; rfl
      | succ t ih =>
        intro ht
        have hlt : t < k - 1 := by omega
        rw [Function.iterate_succ_apply', ih (le_of_lt hlt), Function.iterate_succ_apply']
        have h1 : p^[t] u ≠ w := hpath_ne_w t hlt
        have h2 : p^[t] u ≠ v := hpath_ne_v t (by omega)
        simp [q, h1, h2]
    have hq_v_to_w : q^[k] v = w := by
      have h1 : k = (k - 1) + 1 := (Nat.sub_add_cancel hk_pos).symm
      conv_lhs => rw [h1, Function.iterate_succ_apply]
      have hqv : q v = u := by simp [q, hw_ne_v.symm]
      rw [hqv, hq_path (k - 1) le_rfl]
    simp only [S_R, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hw_ne_v, hrwv, ?_, ?_, ?_⟩
    · simp [q]
    · intro x hxw
      by_cases hxv : x = v
      · subst hxv; simp [q, hxw, hru]
      · simp [q, hxw, hxv, hp.2.1 x hxv]
    · intro x
      obtain ⟨s, hs⟩ := hp.2.2 x
      suffices ∀ t : ℕ, ∀ y : Fin n, p^[t] y = v → ∃ m, q^[m] y = w from this s x hs
      intro t
      induction t with
      | zero =>
        intro y hy
        subst hy
        exact ⟨k, hq_v_to_w⟩
      | succ t ih =>
        intro y hy
        by_cases hyw : y = w
        · exact ⟨0, hyw⟩
        · by_cases hyv : y = v
          · exact ⟨k, by rw [hyv]; exact hq_v_to_w⟩
          · have hqy : q y = p y := by simp [q, hyw, hyv]
            rw [Function.iterate_succ_apply] at hy
            obtain ⟨m, hm⟩ := ih (p y) hy
            exact ⟨m + 1, by rw [Function.iterate_succ_apply, hqy, hm]⟩
  have hpsi_phi : ∀ up ∈ S_L, psi (phi up) = up := by
    intro ⟨u, p⟩ hup
    simp only [S_L, Finset.mem_filter, Finset.mem_univ, true_and] at hup
    rcases hup with ⟨huv, hru, hp⟩
    have hex : ∃ k : ℕ, p^[k] u = v := hp.2.2 u
    set k := Nat.find hex
    set w := p^[k - 1] u
    have hk_pos : 0 < k := by
      by_contra h0
      have hk0 : k = 0 := Nat.eq_zero_of_not_pos h0
      have hspec : p^[k] u = v := Nat.find_spec hex
      rw [hk0] at hspec
      exact huv hspec
    have hw_ne_v : w ≠ v := Nat.find_min hex (Nat.sub_lt hk_pos Nat.one_pos)
    have hpw : p w = v := by
      have hspec : p^[k] u = v := Nat.find_spec hex
      have h1 : k - 1 + 1 = k := Nat.sub_add_cancel hk_pos
      rw [← h1, Function.iterate_succ_apply'] at hspec
      exact hspec
    have hphi_eq : phi (u, p) =
        (w, fun x => if x = w then w else if x = v then u else p x) := by
      simp [phi, hex, k, w]
    rw [hphi_eq]
    simp only [psi, Prod.mk.injEq]
    refine ⟨by simp [hw_ne_v.symm], ?_⟩
    funext x
    by_cases hxv : x = v
    · subst hxv; simp [hp.1]
    · by_cases hxw : x = w
      · subst hxw; simp [hxv, hpw]
      · simp [hxv, hxw]
  have hphi_psi : ∀ wq ∈ S_R, phi (psi wq) = wq := by
    intro ⟨w, q⟩ hwq
    simp only [S_R, Finset.mem_filter, Finset.mem_univ, true_and] at hwq
    rcases hwq with ⟨hwv, hrwv, hq⟩
    set u := q v
    set p : Fin n → Fin n := fun x => if x = v then v else if x = w then v else q x
    have hexq : ∃ m : ℕ, q^[m] v = w := hq.2.2 v
    set m := Nat.find hexq
    have hm_pos : 0 < m := by
      by_contra h0
      have hm0 : m = 0 := Nat.eq_zero_of_not_pos h0
      have hspec : q^[m] v = w := Nat.find_spec hexq
      rw [hm0] at hspec
      exact hwv hspec.symm
    have hq_ne_w : ∀ t, t < m → q^[t] v ≠ w := fun t ht => Nat.find_min hexq ht
    have hq_ne_v : ∀ t, 0 < t → t < m → q^[t] v ≠ v :=
      fun t ht _ => arb_no_self_cycle7704 hq hwv.symm ht
    have hp_path : ∀ t, t ≤ m - 1 → p^[t] u = q^[t + 1] v := by
      intro t
      induction t with
      | zero => intro _; rfl
      | succ t ih =>
        intro ht
        have hlt : t < m - 1 := by omega
        rw [Function.iterate_succ_apply', ih (le_of_lt hlt)]
        have h1 : q^[t + 1] v ≠ v := hq_ne_v (t + 1) (Nat.succ_pos t) (by omega)
        have h2 : q^[t + 1] v ≠ w := hq_ne_w (t + 1) (by omega)
        simp only [p, h1, h2, ↓reduceIte]
        exact (Function.iterate_succ_apply' q (t + 1) v).symm
    have hpm : p^[m] u = v := by
      have h1 : m = (m - 1) + 1 := (Nat.sub_add_cancel hm_pos).symm
      rw [h1, Function.iterate_succ_apply', hp_path (m - 1) le_rfl]
      have hspec := Nat.find_spec hexq
      have h2 : m - 1 + 1 = m := Nat.sub_add_cancel hm_pos
      rw [h2, hspec]
      simp [p, hwv]
    have hexp : ∃ k : ℕ, p^[k] u = v := ⟨m, hpm⟩
    have hfind_eq : Nat.find hexp = m := by
      apply le_antisymm
      · exact Nat.find_min' hexp hpm
      · by_contra hlt
        push Not at hlt
        have hspec := Nat.find_spec hexp
        set k := Nat.find hexp
        have hk_le : k ≤ m - 1 := by omega
        rw [hp_path k hk_le] at hspec
        have hne : q^[k + 1] v ≠ v := by
          by_cases hk1 : k + 1 < m
          · exact hq_ne_v (k + 1) (Nat.succ_pos k) hk1
          · have : k + 1 = m := by omega
            rw [this, Nat.find_spec hexq]
            exact hwv
        exact hne hspec
    have hw_eq : p^[Nat.find hexp - 1] u = w := by
      rw [hfind_eq, hp_path (m - 1) le_rfl]
      have h2 : m - 1 + 1 = m := Nat.sub_add_cancel hm_pos
      rw [h2]
      exact Nat.find_spec hexq
    change phi (u, p) = (w, q)
    simp only [phi, hexp, ↓reduceDIte, hw_eq, Prod.mk.injEq, true_and]
    funext x
    by_cases hxw : x = w
    · subst hxw; simp [hq.1]
    · by_cases hxv : x = v
      · subst hxv; simp [hxw, u]
      · simp [p, hxw, hxv]
  have hpsi_mem : ∀ wq ∈ S_R, psi wq ∈ S_L := by
    intro ⟨w, q⟩ hwq
    simp only [S_R, Finset.mem_filter, Finset.mem_univ, true_and] at hwq
    rcases hwq with ⟨hwv, hrwv, hq⟩
    set u := q v
    set p : Fin n → Fin n := fun x => if x = v then v else if x = w then v else q x
    have huv : u ≠ v := arb_no_self_cycle7704 hq hwv.symm Nat.one_pos
    have hru : 0 < r (v, u) := hq.2.1 v hwv.symm
    simp only [S_L, psi, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨huv, hru, ?_, ?_, ?_⟩
    · simp
    · intro x hxv
      by_cases hxw : x = w
      · subst hxw; simp [hxv, hrwv]
      · simp [hxv, hxw, hq.2.1 x hxw]
    · intro x
      obtain ⟨s, hs⟩ := hq.2.2 x
      suffices ∀ t : ℕ, ∀ y : Fin n, q^[t] y = w → ∃ m, p^[m] y = v from this s x hs
      intro t
      induction t with
      | zero =>
        intro y hy
        subst hy
        exact ⟨1, by simp [p]⟩
      | succ t ih =>
        intro y hy
        by_cases hyv : y = v
        · exact ⟨0, hyv⟩
        · by_cases hyw : y = w
          · exact ⟨1, by simp [p, hyw, hwv]⟩
          · have hpy : p y = q y := by simp [p, hyv, hyw]
            rw [Function.iterate_succ_apply] at hy
            obtain ⟨m, hm⟩ := ih (q y) hy
            exact ⟨m + 1, by rw [Function.iterate_succ_apply, hpy, hm]⟩
  refine Finset.sum_bij (fun up _ => phi up) hphi_mem ?_ ?_ ?_
  · intro up1 h1 up2 h2 heq
    have := congrArg psi heq
    rw [hpsi_phi up1 h1, hpsi_phi up2 h2] at this
    exact this
  · intro wq hwq
    exact ⟨psi wq, hpsi_mem wq hwq, hphi_psi wq hwq⟩
  · intro ⟨u, p⟩ hup
    simp only [S_L, Finset.mem_filter, Finset.mem_univ, true_and] at hup
    rcases hup with ⟨huv, _, hp⟩
    have hex : ∃ k : ℕ, p^[k] u = v := hp.2.2 u
    set k := Nat.find hex
    set w := p^[k - 1] u
    have hk_pos : 0 < k := by
      by_contra h0
      have hk0 : k = 0 := Nat.eq_zero_of_not_pos h0
      have hspec : p^[k] u = v := Nat.find_spec hex
      rw [hk0] at hspec
      exact huv hspec
    have hw_ne_v : w ≠ v := Nat.find_min hex (Nat.sub_lt hk_pos Nat.one_pos)
    have hpw : p w = v := by
      have hspec : p^[k] u = v := Nat.find_spec hex
      have h1 : k - 1 + 1 = k := Nat.sub_add_cancel hk_pos
      rw [← h1, Function.iterate_succ_apply'] at hspec
      exact hspec
    have hphi_eq : phi (u, p) =
        (w, fun x => if x = w then w else if x = v then u else p x) := by
      simp [phi, hex, k, w]
    rw [hphi_eq]
    dsimp only
    have hl : Finset.prod (Finset.univ.erase v) (fun x => r (x, p x)) =
        r (w, v) * Finset.prod ((Finset.univ.erase v).erase w) (fun x => r (x, p x)) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hw_ne_v, Finset.mem_univ w⟩), hpw]
    have hr_prod : Finset.prod (Finset.univ.erase w)
          (fun x => r (x, if x = w then w else if x = v then u else p x)) =
        r (v, u) * Finset.prod ((Finset.univ.erase w).erase v)
          (fun x => r (x, if x = w then w else if x = v then u else p x)) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hw_ne_v.symm, Finset.mem_univ v⟩)]
      simp [hw_ne_v.symm]
    rw [hl, hr_prod]
    have hset : (Finset.univ.erase v).erase w = (Finset.univ.erase w).erase v := by
      ext x; simp [and_comm]
    have hprod_eq : Finset.prod ((Finset.univ.erase v).erase w) (fun x => r (x, p x)) =
        Finset.prod ((Finset.univ.erase w).erase v)
          (fun x => r (x, if x = w then w else if x = v then u else p x)) := by
      rw [← hset]
      refine Finset.prod_congr rfl (fun x hx => ?_)
      simp only [Finset.mem_erase] at hx
      simp [hx.1, hx.2.1]
    rw [hprod_eq]
    ring

private def lap7704 {n : ℕ} (r : Fin n × Fin n → ℝ) (x : Fin n → ℝ) (v : Fin n) : ℝ :=
  Finset.sum Finset.univ (fun u : Fin n => r (v, u) * x v - r (u, v) * x u)

private lemma lap7704_sum_zero {n : ℕ} (r : Fin n × Fin n → ℝ) (x : Fin n → ℝ) :
    Finset.sum Finset.univ (fun v : Fin n => lap7704 r x v) = 0 := by
  unfold lap7704
  simp only [Finset.sum_sub_distrib]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun v u => r (u, v) * x u)]
  exact sub_self _

private lemma lap7704_ker_trivial {n : ℕ} [Nonempty (Fin n)] (r : Fin n × Fin n → ℝ)
    (hr : ∀ e, 0 ≤ r e)
    (hconn : ∀ x y : Fin n, Relation.ReflTransGen (fun a b => 0 < r (a, b)) x y)
    (x : Fin n → ℝ) (hlap : ∀ v, lap7704 r x v = 0)
    (hsum : Finset.sum Finset.univ x = 0) : x = 0 := by
  let p0 : Fin n → ℝ := fun v => treeWeight7704 r v
  have hp0_pos : ∀ v, 0 < p0 v := fun v => treeWeight7704_pos r hconn v
  have hp0_lap : ∀ v, lap7704 r p0 v = 0 := by
    intro v
    unfold lap7704
    rw [Finset.sum_sub_distrib, sub_eq_zero]
    exact treeWeight7704_balance r hr v
  obtain ⟨v0, _, hv0⟩ := Finset.exists_max_image Finset.univ (fun v => x v / p0 v) Finset.univ_nonempty
  let M : ℝ := x v0 / p0 v0
  let y : Fin n → ℝ := fun v => M * p0 v - x v
  have hy_nonneg : ∀ v, 0 ≤ y v := by
    intro v
    have hle : x v / p0 v ≤ M := hv0 v (Finset.mem_univ v)
    have hmul : x v ≤ M * p0 v := (div_le_iff₀ (hp0_pos v)).mp hle
    exact sub_nonneg.mpr hmul
  have hy_v0 : y v0 = 0 := by
    change (x v0 / p0 v0) * p0 v0 - x v0 = 0
    rw [div_mul_cancel₀ _ (ne_of_gt (hp0_pos v0)), sub_self]
  have hy_lap : ∀ v, lap7704 r y v = 0 := by
    intro v
    have hlin : lap7704 r y v = M * lap7704 r p0 v - lap7704 r x v := by
      unfold lap7704
      simp only [y, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun u _ => by ring)
    rw [hlin, hp0_lap v, hlap v, mul_zero, sub_self]
  have hy_prop : ∀ a b : Fin n, 0 < r (a, b) → y b = 0 → y a = 0 := by
    intro a b hab hyb
    have hb := hy_lap b
    unfold lap7704 at hb
    simp only [hyb, mul_zero, zero_sub, Finset.sum_neg_distrib, neg_eq_zero] at hb
    have hterm : r (a, b) * y a = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun u _ => mul_nonneg (hr (u, b)) (hy_nonneg u))).mp hb a (Finset.mem_univ a)
    exact (mul_eq_zero.mp hterm).resolve_left (ne_of_gt hab)
  have hy_all : ∀ u : Fin n, y u = 0 := by
    intro u
    have hpath := hconn u v0
    induction hpath using Relation.ReflTransGen.head_induction_on with
    | refl => exact hy_v0
    | head hab _ ih => exact hy_prop _ _ hab ih
  have hx_eq : ∀ u, x u = M * p0 u := fun u => (sub_eq_zero.mp (hy_all u)).symm
  have hM0 : M = 0 := by
    have hs : Finset.sum Finset.univ (fun u => M * p0 u) = 0 := by
      simpa only [← hx_eq] using hsum
    rw [← Finset.mul_sum] at hs
    have hpos : 0 < Finset.sum Finset.univ p0 :=
      Finset.sum_pos (fun u _ => hp0_pos u) Finset.univ_nonempty
    exact (mul_eq_zero.mp hs).resolve_right (ne_of_gt hpos)
  funext u
  rw [hx_eq u, hM0, zero_mul]
  rfl

theorem wishpool_solution : wishpool_target_prop := by
  classical
  intro n baseRate inputOne inputTwo output
  dsimp only
  intro h_nonneg h_in1_ne h_in2_ne h_in_ne h_in_rev_ne
    h_b1 h_b1r h_b2 h_b2r h_conn h_out_ne h_bo h_bor
  have : Nonempty (Fin n) := ⟨inputOne.1⟩
  have : NeZero n := ⟨fun h0 => by subst h0; exact Fin.elim0 inputOne.1⟩
  let S : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun x v => if v = 0 then Finset.sum Finset.univ x else lap7704 baseRate x v
      map_add' := fun x y => by
        funext v
        dsimp only [Pi.add_apply]
        by_cases hv : v = 0
        · simp [hv, Finset.sum_add_distrib]
        · simp only [hv, ↓reduceIte]
          unfold lap7704
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun u _ => by simp only [Pi.add_apply]; ring)
      map_smul' := fun c x => by
        funext v
        dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        by_cases hv : v = 0
        · simp [hv, Finset.mul_sum]
        · simp only [hv, ↓reduceIte]
          unfold lap7704
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun u _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring) }
  have hS_inj : Function.Injective S := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker] at hx
    have hsum : Finset.sum Finset.univ x = 0 := by
      have h0 := congrFun hx 0
      simpa [S] using h0
    have hlap_ne : ∀ v : Fin n, v ≠ 0 → lap7704 baseRate x v = 0 := by
      intro v hv
      have hv0 := congrFun hx v
      simpa [S, hv] using hv0
    have hlap0 : lap7704 baseRate x 0 = 0 := by
      have htot := lap7704_sum_zero baseRate x
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin n))] at htot
      have hrest : Finset.sum (Finset.univ.erase (0 : Fin n)) (fun v => lap7704 baseRate x v) = 0 :=
        Finset.sum_eq_zero (fun v hv => hlap_ne v (Finset.ne_of_mem_erase hv))
      linarith
    have hlap : ∀ v, lap7704 baseRate x v = 0 := fun v =>
      if hv : v = 0 then hv ▸ hlap0 else hlap_ne v hv
    exact lap7704_ker_trivial baseRate h_nonneg h_conn x hlap hsum
  let e : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) := LinearEquiv.ofInjectiveEndo S hS_inj
  let d1 : Fin n → ℝ := fun v => (if v = inputOne.1 then (1 : ℝ) else 0) - (if v = inputOne.2 then 1 else 0)
  let d2 : Fin n → ℝ := fun v => (if v = inputTwo.1 then (1 : ℝ) else 0) - (if v = inputTwo.2 then 1 else 0)
  let rhs0 : Fin n → ℝ := fun v => if v = 0 then 1 else 0
  let rhs1 : Fin n → ℝ := fun v => if v = 0 then 0 else -d1 v
  let rhs2 : Fin n → ℝ := fun v => if v = 0 then 0 else -d2 v
  let p0 := e.symm rhs0
  let u1 := e.symm rhs1
  let u2 := e.symm rhs2
  let evalOut : (Fin n → ℝ) → ℝ := fun p =>
    baseRate output * p output.1 - baseRate (output.2, output.1) * p output.2
  refine ⟨evalOut p0, evalOut u1, evalOut u2, ?_⟩
  intro forwardOne backwardOne forwardTwo backwardTwo hf1 hb1 hf2 hb2
  set rate : Fin n × Fin n → ℝ := fun edge =>
    if edge = inputOne then forwardOne
    else if edge = (inputOne.2, inputOne.1) then backwardOne
    else if edge = inputTwo then forwardTwo
    else if edge = (inputTwo.2, inputTwo.1) then backwardTwo
    else baseRate edge
  have hrate_nonneg : ∀ edge, 0 ≤ rate edge := by
    intro edge
    simp only [rate]
    split_ifs
    · exact le_of_lt hf1
    · exact le_of_lt hb1
    · exact le_of_lt hf2
    · exact le_of_lt hb2
    · exact h_nonneg edge
  have hrate_ge : ∀ edge, baseRate edge ≤ rate edge := by
    intro edge
    simp only [rate]
    split_ifs with h1 h2 h3 h4
    · rw [h1, h_b1]; exact le_of_lt hf1
    · rw [h2, h_b1r]; exact le_of_lt hb1
    · rw [h3, h_b2]; exact le_of_lt hf2
    · rw [h4, h_b2r]; exact le_of_lt hb2
    · exact le_rfl
  have hrate_conn : ∀ x y : Fin n, Relation.ReflTransGen (fun a b => 0 < rate (a, b)) x y :=
    fun x y => by
    induction h_conn x y using Relation.ReflTransGen.head_induction_on with
    | refl => exact Relation.ReflTransGen.refl
    | head hab _ ih => exact Relation.ReflTransGen.head (lt_of_lt_of_le hab (hrate_ge _)) ih
  set tw : Fin n → ℝ := fun root => treeWeight7704 rate root
  set Z : ℝ := Finset.sum Finset.univ tw
  have hZ_pos : 0 < Z := Finset.sum_pos (fun v _ => treeWeight7704_pos rate hrate_conn v) Finset.univ_nonempty
  set prob : Fin n → ℝ := fun v => tw v / Z
  have hprob_sum : Finset.sum Finset.univ prob = 1 := by
    simp only [prob, ← Finset.sum_div]
    exact div_self (ne_of_gt hZ_pos)
  have hprob_lap : ∀ v, lap7704 rate prob v = 0 := by
    intro v
    unfold lap7704
    have hbal := treeWeight7704_balance rate hrate_nonneg v
    have h1 : Finset.sum Finset.univ (fun u => rate (v, u) * prob v - rate (u, v) * prob u) =
        (Finset.sum Finset.univ (fun u => rate (v, u) * tw v) -
         Finset.sum Finset.univ (fun u => rate (u, v) * tw u)) / Z := by
      rw [Finset.sum_sub_distrib, sub_div, Finset.sum_div, Finset.sum_div]
      congr 1 <;> refine Finset.sum_congr rfl (fun u _ => by simp only [prob]; ring)
    rw [h1, hbal, sub_self, zero_div]
  let J1 : ℝ := rate inputOne * prob inputOne.1 - rate (inputOne.2, inputOne.1) * prob inputOne.2
  let J2 : ℝ := rate inputTwo * prob inputTwo.1 - rate (inputTwo.2, inputTwo.1) * prob inputTwo.2
  -- Show lap7704 rate prob v = lap7704 baseRate prob v + J1 * d1 v + J2 * d2 v
  have hdiff_lap : ∀ v, lap7704 rate prob v = lap7704 baseRate prob v + J1 * d1 v + J2 * d2 v := by
    intro v
    have hsub : lap7704 rate prob v - lap7704 baseRate prob v =
        Finset.sum Finset.univ (fun u : Fin n =>
          (rate (v, u) - baseRate (v, u)) * prob v - (rate (u, v) - baseRate (u, v)) * prob u) := by
      unfold lap7704
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun u _ => by ring)
    have hdelta : ∀ e : Fin n × Fin n, rate e - baseRate e =
        (if e = inputOne then forwardOne else 0) +
        (if e = (inputOne.2, inputOne.1) then backwardOne else 0) +
        (if e = inputTwo then forwardTwo else 0) +
        (if e = (inputTwo.2, inputTwo.1) then backwardTwo else 0) := by
      intro e
      have h1r : inputOne ≠ (inputOne.2, inputOne.1) := fun h => h_in1_ne (congrArg Prod.fst h)
      have h2r : inputTwo ≠ (inputTwo.2, inputTwo.1) := fun h => h_in2_ne (congrArg Prod.fst h)
      have h1r2 : (inputOne.2, inputOne.1) ≠ inputTwo := fun h => h_in_rev_ne (by
        cases inputOne; cases inputTwo; simp only [Prod.mk.injEq] at h ⊢; exact ⟨h.2, h.1⟩)
      have h1r2r : (inputOne.2, inputOne.1) ≠ (inputTwo.2, inputTwo.1) := fun h => h_in_ne (by
        cases inputOne; cases inputTwo; simp only [Prod.mk.injEq] at h ⊢; exact ⟨h.2, h.1⟩)
      simp only [rate]
      by_cases he1 : e = inputOne
      · subst he1; simp [h_b1, h1r, h_in_ne, h_in_rev_ne]
      · by_cases he1r : e = (inputOne.2, inputOne.1)
        · subst he1r; simp [he1, h_b1r, h1r2, h1r2r]
        · by_cases he2 : e = inputTwo
          · subst he2; simp [he1, he1r, h_b2, h2r]
          · by_cases he2r : e = (inputTwo.2, inputTwo.1)
            · subst he2r; simp [he1, he1r, he2, h_b2r]
            · simp [he1, he1r, he2, he2r]
    have hr1 : rate inputOne = forwardOne := by simp [rate]
    have hr1r : rate (inputOne.2, inputOne.1) = backwardOne := by
      have h1r : (inputOne.2, inputOne.1) ≠ inputOne := fun h => h_in1_ne (congrArg Prod.snd h)
      simp [rate, h1r]
    have hr2 : rate inputTwo = forwardTwo := by
      have h21 : inputTwo ≠ inputOne := h_in_ne.symm
      have h21r : inputTwo ≠ (inputOne.2, inputOne.1) := fun h => h_in_rev_ne (by
        cases inputOne; cases inputTwo; simp only [Prod.mk.injEq] at h ⊢; exact ⟨h.2.symm, h.1.symm⟩)
      simp [rate, h21, h21r]
    have hr2r : rate (inputTwo.2, inputTwo.1) = backwardTwo := by
      have h2r1 : (inputTwo.2, inputTwo.1) ≠ inputOne := h_in_rev_ne.symm
      have h2r1r : (inputTwo.2, inputTwo.1) ≠ (inputOne.2, inputOne.1) := fun h => h_in_ne (by
        cases inputOne; cases inputTwo; simp only [Prod.mk.injEq] at h ⊢; exact ⟨h.2.symm, h.1.symm⟩)
      have h2r2 : (inputTwo.2, inputTwo.1) ≠ inputTwo := fun h => h_in2_ne (congrArg Prod.snd h)
      simp [rate, h2r1, h2r1r, h2r2]
    have hsum_eval : ∀ (a b : Fin n) (c : ℝ),
        Finset.sum Finset.univ (fun u : Fin n => (if (v, u) = (a, b) then c else 0) * prob v) =
        if v = a then c * prob a else 0 := by
      intro a b c
      simp only [Prod.mk.injEq]
      by_cases hva : v = a
      · subst hva; simp
      · simp [hva]
    have hsum_eval2 : ∀ (a b : Fin n) (c : ℝ),
        Finset.sum Finset.univ (fun u : Fin n => (if (u, v) = (a, b) then c else 0) * prob u) =
        if v = b then c * prob a else 0 := by
      intro a b c
      simp only [Prod.mk.injEq]
      by_cases hvb : v = b
      · subst hvb; simp
      · simp [hvb]
    have hcalc : lap7704 rate prob v - lap7704 baseRate prob v = J1 * d1 v + J2 * d2 v := by
      rw [hsub]
      simp only [hdelta, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have ha1 := hsum_eval inputOne.1 inputOne.2 forwardOne
      have hb1' := hsum_eval inputOne.2 inputOne.1 backwardOne
      have ha2 := hsum_eval inputTwo.1 inputTwo.2 forwardTwo
      have hb2' := hsum_eval inputTwo.2 inputTwo.1 backwardTwo
      have hc1 := hsum_eval2 inputOne.1 inputOne.2 forwardOne
      have hd1' := hsum_eval2 inputOne.2 inputOne.1 backwardOne
      have hc2 := hsum_eval2 inputTwo.1 inputTwo.2 forwardTwo
      have hd2' := hsum_eval2 inputTwo.2 inputTwo.1 backwardTwo
      simp only [Prod.mk.eta] at ha1 hb1' ha2 hb2' hc1 hd1' hc2 hd2'
      rw [ha1, hb1', ha2, hb2', hc1, hd1', hc2, hd2']
      simp only [J1, J2, d1, d2, hr1, hr1r, hr2, hr2r]
      split_ifs <;> ring
    linarith
  have hS_prob : S prob = rhs0 + J1 • rhs1 + J2 • rhs2 := by
    funext v
    simp only [S, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      rhs0, rhs1, rhs2]
    split_ifs with hv
    · rw [hprob_sum]; ring
    · have hl := hprob_lap v
      rw [hdiff_lap v] at hl
      linarith
  have hprob_eq : prob = p0 + J1 • u1 + J2 • u2 := by
    have h1 : e prob = rhs0 + J1 • rhs1 + J2 • rhs2 := hS_prob
    calc prob = e.symm (e prob) := (e.symm_apply_apply prob).symm
      _ = e.symm (rhs0 + J1 • rhs1 + J2 • rhs2) := by rw [h1]
      _ = p0 + J1 • u1 + J2 • u2 := by simp [p0, u1, u2]
  have hro : rate output = baseRate output := by
    simp only [rate]
    split_ifs with h1 h2 h3 h4
    · exfalso; rw [h1, h_b1] at h_bo; exact lt_irrefl 0 h_bo
    · exfalso; rw [h2, h_b1r] at h_bo; exact lt_irrefl 0 h_bo
    · exfalso; rw [h3, h_b2] at h_bo; exact lt_irrefl 0 h_bo
    · exfalso; rw [h4, h_b2r] at h_bo; exact lt_irrefl 0 h_bo
    · rfl
  have hror : rate (output.2, output.1) = baseRate (output.2, output.1) := by
    simp only [rate]
    split_ifs with h1 h2 h3 h4
    · exfalso; rw [h1, h_b1] at h_bor; exact lt_irrefl 0 h_bor
    · exfalso; rw [h2, h_b1r] at h_bor; exact lt_irrefl 0 h_bor
    · exfalso; rw [h3, h_b2] at h_bor; exact lt_irrefl 0 h_bor
    · exfalso; rw [h4, h_b2r] at h_bor; exact lt_irrefl 0 h_bor
    · rfl
  have hmain : rate output * prob output.1 - rate (output.2, output.1) * prob output.2 =
      evalOut p0 + evalOut u1 * J1 + evalOut u2 * J2 := by
    rw [hro, hror, hprob_eq]
    simp only [evalOut, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  simp only [prob, Z, tw, treeWeight7704, isArb7704, J1, J2] at hmain
  convert hmain <;> (try ext parent; simp [rate])
