namespace CollatzResearch

theorem two_dvd_of_two_dvd_three_mul {m : Nat} (h : 2 ∣ 3 * m) : 2 ∣ m := by
  rw [Nat.dvd_iff_mod_eq_zero] at h ⊢
  omega

theorem pow_two_dvd_of_dvd_three_mul : ∀ (d m : Nat), 2 ^ d ∣ 3 * m → 2 ^ d ∣ m
  | 0, m, _ => Nat.one_dvd m
  | d + 1, m, h => by
    have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by
      rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow] at h
    have h2 : 2 ∣ 3 * m := Nat.dvd_trans ⟨2 ^ d, rfl⟩ h
    obtain ⟨m', hm'⟩ := two_dvd_of_two_dvd_three_mul h2
    have hmul : 2 * 2 ^ d ∣ 2 * (3 * m') := by
      have heq : 3 * m = 2 * (3 * m') := by rw [hm']; omega
      rwa [← heq]
    have hd : 2 ^ d ∣ 3 * m' := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hmul
    have hm'dvd : 2 ^ d ∣ m' := pow_two_dvd_of_dvd_three_mul d m' hd
    rw [hpow, hm']
    exact Nat.mul_dvd_mul_left 2 hm'dvd

theorem pow_two_dvd_of_mul_pow_three (d : Nat) : ∀ (k m : Nat), 2 ^ d ∣ 3 ^ k * m → 2 ^ d ∣ m
  | 0, m, h => by simpa using h
  | k + 1, m, h => by
    have h1 : 3 ^ (k + 1) * m = 3 * (3 ^ k * m) := by
      rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_left_comm]
    rw [h1] at h
    exact pow_two_dvd_of_mul_pow_three d k m (pow_two_dvd_of_dvd_three_mul d (3 ^ k * m) h)

theorem nodup_of_getElem_inj {α : Type} :
    ∀ (xs : List α),
      (∀ (i j : Nat) (hi : i < xs.length) (hj : j < xs.length), i < j → xs[i] ≠ xs[j]) →
      xs.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    rw [List.nodup_cons]
    constructor
    · intro hx
      obtain ⟨j, hj, heq⟩ := List.mem_iff_getElem.mp hx
      have hne := h 0 (j + 1) (by simp) (by simp [hj]) (Nat.zero_lt_succ j)
      exact hne (by simpa using heq.symm)
    · apply nodup_of_getElem_inj xs
      intro i j hi hj hij
      exact h (i + 1) (j + 1) (by simp [hi]) (by simp [hj]) (Nat.add_lt_add_right hij 1)

theorem nodup_map_range {α : Type} (f : Nat → α) (M : Nat)
    (hinj : ∀ i j, i < M → j < M → f i = f j → i = j) :
    ((List.range M).map f).Nodup := by
  apply nodup_of_getElem_inj
  intro i j hi hj hij heq
  have hlen : ((List.range M).map f).length = M := by simp
  have hiM : i < M := by omega
  have hjM : j < M := by omega
  simp only [List.getElem_map, List.getElem_range] at heq
  have := hinj i j hiM hjM heq
  omega

def collatzAccel (x : Nat) : Nat :=
  if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

def collatzIter : Nat → Nat → Nat
  | 0, x => x
  | k + 1, x => collatzAccel (collatzIter k x)

def orbit (x t : Nat) : Nat :=
  collatzIter t x

theorem orbit_zero (x : Nat) : orbit x 0 = x := rfl

theorem orbit_succ (x t : Nat) : orbit x (t + 1) = collatzAccel (orbit x t) := rfl

theorem orbit_add (x t1 t2 : Nat) : orbit x (t1 + t2) = orbit (orbit x t1) t2 := by
  induction t2 with
  | zero => rfl
  | succ k ih =>
    rw [← Nat.add_assoc, orbit_succ, orbit_succ, ih]

def parity (x t : Nat) : Bool :=
  decide (orbit x t % 2 = 1)

def parityBlock (x D : Nat) : List Bool :=
  (List.range D).map (parity x)

def stepBlock (acc : Nat × Nat × Nat) (b : Bool) : Nat × Nat × Nat :=
  let (k, r, pow2) := acc
  if b then (k + 1, 3 * r + pow2, 2 * pow2) else (k, r, 2 * pow2)

def kOfBlock (bs : List Bool) : Nat :=
  (bs.foldl stepBlock (0, 0, 1)).1

def rOfBlock (bs : List Bool) : Nat :=
  (bs.foldl stepBlock (0, 0, 1)).2.1

private theorem foldl_stepBlock_pow2 (bs : List Bool) :
    ∀ acc : Nat × Nat × Nat,
      (bs.foldl stepBlock acc).2.2 = 2 ^ bs.length * acc.2.2 := by
  induction bs with
  | nil =>
    intro acc
    simp
  | cons b bs ih =>
    intro acc
    rw [List.foldl_cons, ih (stepBlock acc b), List.length_cons, Nat.pow_succ]
    dsimp [stepBlock]
    cases b <;> simp <;> ac_rfl

private theorem foldl_stepBlock_append_one (bs : List Bool) (b : Bool) :
    stepBlock (bs.foldl stepBlock (0, 0, 1)) b =
      (bs ++ [b]).foldl stepBlock (0, 0, 1) := by
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem parityBlock_succ (x D : Nat) :
    parityBlock x (D + 1) = parityBlock x D ++ [parity x D] := by
  simp only [parityBlock, List.range_succ, List.map_append, List.map_cons, List.map_nil]

theorem affine_block_identity (x : Nat) :
    ∀ D : Nat,
      2 ^ D * orbit x D =
        3 ^ kOfBlock (parityBlock x D) * x + rOfBlock (parityBlock x D)
  | 0 => by simp [orbit, collatzIter, parityBlock, kOfBlock, rOfBlock]
  | D + 1 => by
    have ih := affine_block_identity x D
    have hpow2 : ((parityBlock x D).foldl stepBlock (0, 0, 1)).2.2 = 2 ^ D := by
      rw [foldl_stepBlock_pow2]
      simp [parityBlock]
    rw [parityBlock_succ]
    unfold kOfBlock rOfBlock
    rw [← foldl_stepBlock_append_one]
    dsimp [stepBlock]
    rw [hpow2]
    cases hb : parity x D with
    | false =>
      have heven : orbit x D % 2 = 0 := by
        simp [parity] at hb
        omega
      have hnext : 2 * orbit x (D + 1) = orbit x D := by
        rw [orbit_succ]
        dsimp [collatzAccel]
        split <;> omega
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [Nat.pow_succ, Nat.mul_assoc, hnext]
      exact ih
    | true =>
      have hodd : orbit x D % 2 = 1 := by
        simp [parity] at hb
        exact hb
      have hnext : 2 * orbit x (D + 1) = 3 * orbit x D + 1 := by
        rw [orbit_succ]
        dsimp [collatzAccel]
        split <;> omega
      simp only [↓reduceIte]
      rw [Nat.pow_succ, Nat.mul_assoc, hnext, Nat.mul_add, Nat.mul_one, Nat.mul_left_comm, ih,
        Nat.pow_succ]
      have hmul : 3 * (3 ^ kOfBlock (parityBlock x D) * x + rOfBlock (parityBlock x D)) + 2 ^ D =
          (3 ^ kOfBlock (parityBlock x D) * 3) * x + (3 * rOfBlock (parityBlock x D) + 2 ^ D) := by
        rw [Nat.mul_add]
        have : 3 * (3 ^ kOfBlock (parityBlock x D) * x) =
            (3 ^ kOfBlock (parityBlock x D) * 3) * x := by ac_rfl
        omega
      exact hmul

theorem parity_block_separation_lt {y1 y2 D : Nat}
    (hblock : parityBlock y1 D = parityBlock y2 D) (hlt : y1 < y2) :
    2 ^ D ∣ (y2 - y1) ∧ 2 ^ D ≤ y2 := by
  have hid1 := affine_block_identity y1 D
  have hid2 := affine_block_identity y2 D
  rw [hblock] at hid1
  let k := kOfBlock (parityBlock y2 D)
  let r := rOfBlock (parityBlock y2 D)
  have hle_orbit : orbit y1 D ≤ orbit y2 D := by
    have hle_rhs : 3 ^ k * y1 + r ≤ 3 ^ k * y2 + r :=
      Nat.add_le_add_right (Nat.mul_le_mul_left (3 ^ k) (Nat.le_of_lt hlt)) r
    have hpos2 : 0 < 2 ^ D := Nat.pow_pos (by decide : 0 < 2)
    have : 2 ^ D * orbit y1 D ≤ 2 ^ D * orbit y2 D := by
      change 2 ^ D * orbit y1 D ≤ 2 ^ D * orbit y2 D
      rw [hid1, hid2]
      exact hle_rhs
    exact Nat.le_of_mul_le_mul_left this hpos2
  have hdiff : 2 ^ D * (orbit y2 D - orbit y1 D) = 3 ^ k * (y2 - y1) := by
    rw [Nat.mul_sub_left_distrib, hid2, hid1, Nat.add_sub_add_right, ← Nat.mul_sub_left_distrib]
  have hdvd_mul : 2 ^ D ∣ 3 ^ k * (y2 - y1) := ⟨orbit y2 D - orbit y1 D, hdiff.symm⟩
  have hdvd : 2 ^ D ∣ (y2 - y1) := pow_two_dvd_of_mul_pow_three D k (y2 - y1) hdvd_mul
  have hpos_diff : 0 < y2 - y1 := by omega
  have hle_diff : 2 ^ D ≤ y2 - y1 := Nat.le_of_dvd hpos_diff hdvd
  exact ⟨hdvd, by omega⟩

theorem parityBlock_odd_count_succ (x t : Nat) :
    kOfBlock (parityBlock x (t+1)) =
      if parity x t then kOfBlock (parityBlock x t)+1 else kOfBlock (parityBlock x t) := by
  rw [parityBlock_succ]
  simp only [kOfBlock, ← foldl_stepBlock_append_one, stepBlock]
  split <;> rfl

theorem parity_count_split (y l k : Nat) :
    kOfBlock (parityBlock y (l+k))=kOfBlock (parityBlock y l)+kOfBlock (parityBlock (orbit y l) k) := by
  induction k with
  | zero => simp [parityBlock,kOfBlock]
  | succ k ih =>
    rw [←Nat.add_assoc,parityBlock_odd_count_succ,ih,parityBlock_odd_count_succ]
    simp only [parity,orbit_add y l k]
    split <;> simp_all [Nat.add_assoc]

private def richWords : Nat → Nat → List (List Bool)
  | 0, q => if q = 0 then [[]] else []
  | d+1, q => ((richWords d q).map (false :: ·)) ++
      ((richWords d (q-1)).map (true :: ·))

private theorem richWords_complete (bs : List Bool) (q : Nat) (h : q ≤ bs.count true) :
    bs ∈ richWords bs.length q := by
  induction bs generalizing q with
  | nil => simp at h; simp [richWords,h]
  | cons b bs ih =>
    cases b with
    | false =>
      simp at h
      simp [richWords, ih q h]
    | true =>
      have h' : q-1 ≤ bs.count true := by simp at h; omega
      simp [richWords, ih (q-1) h']

private theorem richWords_bound (d q : Nat) :
    (richWords d q).length * 2^q ≤ 3^d := by
  induction d generalizing q with
  | zero => cases q <;> simp [richWords]
  | succ d ih =>
    cases q with
    | zero =>
      have h := ih 0
      simp [richWords,Nat.pow_succ] at h ⊢
      omega
    | succ q =>
      have h := ih (q+1)
      have h' := ih q
      simp only [richWords,Nat.add_sub_cancel,List.length_append,List.length_map,Nat.add_mul]
      rw [Nat.pow_succ 3]
      have eq : (richWords d q).length*2^(q+1) = ((richWords d q).length*2^q)*2 := by
        rw [Nat.pow_succ,Nat.mul_assoc]
      rw [eq]
      omega

private theorem block_count (x d : Nat) :
    kOfBlock (parityBlock x d) = (parityBlock x d).count true := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [parityBlock_odd_count_succ,ih]
    have h : parityBlock x (d+1) = parityBlock x d ++ [parity x d] := by
      simp [parityBlock, List.range_succ]
    rw [h,List.count_append]
    cases parity x d <;> simp

def prefixCandidateCount (start d q : Nat) : Nat :=
  (((List.range (2^d)).map (fun i => parityBlock (start+i) d)).filter
    (fun bs => decide (q ≤ kOfBlock bs))).length

theorem prefix_candidate_count_bound (start d q : Nat) :
    prefixCandidateCount start d q * 2^q ≤ 3^d := by
  let words := (List.range (2^d)).map (fun i => parityBlock (start+i) d)
  have distinct : words.Nodup := by
    apply nodup_map_range
    intro i j hi hj same
    have sep (a b : Nat) (ha : a < b) (hb : b < 2^d)
        (eq : parityBlock (start+a) d = parityBlock (start+b) d) : False := by
      have dv := (parity_block_separation_lt eq (by omega)).1
      have := Nat.le_of_dvd (by omega : 0 < start+b-(start+a)) dv
      omega
    by_cases lt : i < j
    · exact False.elim (sep i j lt hj same)
    · by_cases gt : j < i
      · exact False.elim (sep j i gt hi same.symm)
      · omega
  let survivors := words.filter (fun bs => decide (q ≤ kOfBlock bs))
  have subset : survivors ⊆ richWords d q := by
    intro bs hb
    obtain ⟨hw,pass⟩ := List.mem_filter.mp hb
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hw
    have n := of_decide_eq_true pass
    rw [block_count] at n
    simpa [parityBlock] using richWords_complete _ q n
  have unique : survivors.Nodup := distinct.filter _
  have bound := List.Nodup.length_le_of_subset unique subset
  exact Nat.le_trans (Nat.mul_le_mul_right _ bound) (richWords_bound d q)

theorem five_eighths_candidate_fraction (start n : Nat) :
    prefixCandidateCount start (8*n) (5*n) * 8192^n ≤ 256^n * 6561^n := by
  have h := prefix_candidate_count_bound start (8*n) (5*n)
  rw [Nat.pow_mul, Nat.pow_mul] at h
  change prefixCandidateCount start (8*n) (5*n) * 32^n ≤ 6561^n at h
  have scale := Nat.mul_le_mul_right (256^n) h
  rwa [Nat.mul_assoc, ← Nat.mul_pow, Nat.mul_comm (6561^n)] at scale

theorem affine_ceiling (n d : Nat) :
    2^d*orbit n d < 3^kOfBlock (parityBlock n d)*(n+2^d) := by
  induction d with
  | zero => simp [orbit_zero,parityBlock,kOfBlock]
  | succ d ih =>
    let A := 2^d
    let B := 3^kOfBlock (parityBlock n d)
    let v := orbit n d
    change A*v<B*(n+A) at ih
    have pos : 0<B := Nat.pow_pos (by decide)
    have room := Nat.mul_le_mul_right A (show 1≤B by omega)
    rw [parityBlock_odd_count_succ,Nat.pow_succ 2]
    by_cases ev : v%2=0
    · have step : 2*orbit n (d+1)=v := by
        change 2*collatzAccel v=v; unfold collatzAccel; split <;> omega
      have bit : parity n d=false := by simpa [parity] using ev
      simp only [bit,Bool.false_eq_true,↓reduceIte]
      change A*2*orbit n (d+1)<B*(n+A*2)
      rw [Nat.mul_assoc,step]; grind
    · have step : 2*orbit n (d+1)=3*v+1 := by
        change 2*collatzAccel v=_; unfold collatzAccel; split <;> omega
      have bit : parity n d=true := by simp [parity]; change v%2=1; omega
      simp only [bit,↓reduceIte,Nat.pow_succ]
      change A*2*orbit n (d+1)<B*3*(n+A*2)
      rw [Nat.mul_assoc,step]; grind

theorem record_affine_cost (x t : Nat) (xp : 0<x)
    (low : ∀ i, i<t → orbit x t≤orbit x i) :
    3*(2^t*orbit x t) ≤ 3*(3^kOfBlock (parityBlock x t)*x) +
      kOfBlock (parityBlock x t)*2^t := by
  induction t generalizing x with
  | zero => simp [orbit_zero,parityBlock,kOfBlock]
  | succ t ih =>
    let y := orbit x 1
    have yp : 0<y := by
      change 0<collatzAccel x
      unfold collatzAccel
      split <;> omega
    have shift (i : Nat) : orbit x (i+1)=orbit y i := by
      rw [Nat.add_comm,orbit_add]
    have rest := ih y yp (fun i lt => by
      rw [←shift,←shift]
      exact low _ (by omega))
    have cap : 3^kOfBlock (parityBlock x (t+1))≤2^(t+1) := by
      have floor : orbit x (t+1)≤x := low 0 (by omega)
      have bound := Nat.mul_le_mul_left (2^(t+1)) floor
      rw [affine_block_identity] at bound
      exact Nat.le_of_mul_le_mul_right (by omega) xp
    rw [shift, Nat.add_comm t 1, parity_count_split]
    rw [Nat.add_comm t 1, parity_count_split] at cap
    let k := kOfBlock (parityBlock y t)
    change 3*(2^(1+t)*orbit y t) ≤ 3*(3^(kOfBlock (parityBlock x 1)+k)*x) +
      (kOfBlock (parityBlock x 1)+k)*2^(1+t)
    change 3^(kOfBlock (parityBlock x 1)+k)≤2^(1+t) at cap
    have step : 2*y=3^kOfBlock (parityBlock x 1)*x+kOfBlock (parityBlock x 1) := by
      change 2*collatzAccel x=_
      rw [parityBlock_odd_count_succ]
      simp only [parity,orbit_zero,show kOfBlock (parityBlock x 0)=0 by rfl]
      unfold collatzAccel
      split <;> split <;> simp_all <;> omega
    have price : 3*(3^k*kOfBlock (parityBlock x 1))≤kOfBlock (parityBlock x 1)*2^(1+t) := by
      rw [parityBlock_odd_count_succ] at cap ⊢
      simp only [show kOfBlock (parityBlock x 0)=0 by rfl] at cap ⊢
      by_cases h : parity x 0=true
      · rw [ite_eq_left h,Nat.one_add,Nat.pow_succ'] at cap
        rw [ite_eq_left h,Nat.mul_one,Nat.one_mul]
        exact cap
      · simp [h]
    calc
      _ = 2*(3*(2^t*orbit y t)) := by rw [Nat.pow_add,Nat.pow_one]; ac_rfl
      _ ≤ 2*(3*(3^k*y)+k*2^t) := Nat.mul_le_mul_left 2 rest
      _ = 3*(3^k*(2*y))+k*2^(1+t) := by rw [Nat.mul_add,Nat.pow_add,Nat.pow_one]; ac_rfl
      _ = 3*(3^(kOfBlock (parityBlock x 1)+k)*x)+
          3*(3^k*kOfBlock (parityBlock x 1))+k*2^(1+t) := by
        rw [step,Nat.mul_add,Nat.mul_add,Nat.pow_add 3 (kOfBlock (parityBlock x 1)) k]; ac_rfl
      _ ≤ _ := by rw [Nat.add_mul]; omega

theorem record_source_diameter (x y r t k : Nat) (xp : 0<x)
    (rx : orbit x t=r) (ry : orbit y t=r)
    (kx : kOfBlock (parityBlock x t)=k) (ky : kOfBlock (parityBlock y t)=k)
    (low : ∀ i, i<t → r≤orbit x i) :
    3*r*y ≤ 3*r*x + k*y := by
  have a := record_affine_cost x t xp (by rwa [rx])
  rw [rx,kx] at a
  have f := affine_block_identity y t
  rw [ry,ky] at f
  have b : 3^k*y≤2^t*r := by omega
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos t)
  calc
    _ = 3*(2^t*r)*y := by ac_rfl
    _ ≤ (3*(3^k*x)+k*2^t)*y := Nat.mul_le_mul_right _ a
    _ = 3*x*(3^k*y)+2^t*(k*y) := by rw [Nat.add_mul]; ac_rfl
    _ ≤ 3*x*(2^t*r)+2^t*(k*y) := Nat.add_le_add_right (Nat.mul_le_mul_left _ b) _
    _ = _ := by rw [Nat.mul_add]; ac_rfl

theorem record_source_count (X r t k : Nat) (rp : 0<r)
    (L : List Nat) (nd : L.Nodup)
    (valid : ∀ x∈L, 0<x ∧ x≤X ∧ orbit x t=r ∧ kOfBlock (parityBlock x t)=k ∧
      ∀ i, i<t → r≤orbit x i) :
    L.length ≤ 1+k*X/(3*r) := by
  by_cases empty : L=[]
  · simp [empty]
  obtain ⟨a,am,sm⟩ : ∃ a∈L, ∀ b∈L, a≤b :=
    ⟨L.min (by simpa using empty), List.min_mem _, fun _ hb => List.min_le_of_mem hb⟩
  obtain ⟨ap,_,ar,ak,low⟩ := valid a am
  have sub : L ⊆ List.range' a (1+k*X/(3*r)) := by
    intro b bm
    obtain ⟨_,bx,br,bk,_⟩ := valid b bm
    have ab := sm b bm
    have d := record_source_diameter a b r t k ap ar br ak bk low
    have cap : b-a≤k*X/(3*r) := by
      apply (Nat.le_div_iff_mul_le (by omega : 0<3*r)).mpr
      rw [Nat.mul_comm,Nat.mul_sub]
      have := Nat.mul_le_mul_left k bx
      omega
    rw [List.mem_range'_1]
    omega
  simpa using nd.length_le_of_subset sub

private theorem record_price_drop (y L : Nat) (above : 2^(8*L)≤y)
    (low : kOfBlock (parityBlock y (8*L))<5*L) :
    2^(8*L)*orbit y (8*L)^107 < y^107 := by
  let k := kOfBlock (parityBlock y (8*L))
  have a : 3^k*3 ≤ 243^L := by
    change 3^k*3 ≤ (3^5)^L
    rw [←Nat.pow_mul,←Nat.pow_succ]
    exact Nat.pow_le_pow_right (by decide) low
  have b : 256^L*orbit y (8*L)<243^L*y := by
    have d := affine_ceiling y (8*L)
    rw [Nat.pow_mul 2 8 L] at d
    apply Nat.lt_of_lt_of_le d
    exact Nat.le_trans (Nat.mul_le_mul_left (3^k) (show y+(2^8)^L≤3*y by
      rw [Nat.pow_mul] at above
      omega)) (by rw [←Nat.mul_assoc]; exact Nat.mul_le_mul_right _ a)
  have scalar : 2^(8*L)*(243^L)^107≤(256^L)^107 := by
    rw [Nat.pow_mul,Nat.pow_right_comm 243,Nat.pow_right_comm 256,←Nat.mul_pow]
    exact Nat.pow_le_pow_left (by decide +kernel) _
  apply Nat.lt_of_mul_lt_mul_left (a:=(256^L)^107)
  calc
    _ = 2^(8*L)*(256^L*orbit y (8*L))^107 := by rw [Nat.mul_pow]; ac_rfl
    _ < 2^(8*L)*(243^L*y)^107 :=
      Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left b (by decide)) (Nat.two_pow_pos _)
    _ ≤ _ := by rw [Nat.mul_pow,←Nat.mul_assoc]; exact Nat.mul_le_mul_right _ scalar

theorem record_rich_witness (x M L : Nat) (small : x<2^M)
    (high : ∀ i, i≤108*M → 2^(8*L)≤orbit x i) :
    ∃ t, t≤107*M ∧ (∀ i, i<t → orbit x t≤orbit x i) ∧
      2^(8*L)≤orbit x t ∧ orbit x t<2^M ∧
      5*L≤kOfBlock (parityBlock (orbit x t) (8*L)) := by
  let P (i : Nat) := 2^i*orbit x i^107
  have pick (n : Nat) : ∃ t, t≤n ∧ ∀ j, j≤n → P t≤P j := by
    induction n with
    | zero => exact ⟨0,by omega,fun j le => by rw [show j=0 by omega]; omega⟩
    | succ n ih =>
      obtain ⟨t,le,atT⟩ := ih
      by_cases last : P (n+1)<P t
      · refine ⟨n+1,by omega,fun j hj => ?_⟩
        by_cases eq : j=n+1
        · rw [eq]; omega
        exact Nat.le_trans (Nat.le_of_lt last) (atT j (by omega))
      · refine ⟨t,by omega,fun j hj => ?_⟩
        by_cases eq : j=n+1
        · rw [eq]; omega
        exact atT j (by omega)
  obtain ⟨t,le,best⟩ := pick (108*M)
  have floor := high t le
  have pos := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) floor
  have recd (i : Nat) (lt : i≤t) : orbit x t≤orbit x i := by
    apply Nat.le_of_not_gt
    intro gt
    have worse : P i<P t := Nat.lt_of_le_of_lt
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<2) lt))
      (Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left gt (by decide)) (Nat.two_pow_pos _))
    exact Nat.not_lt_of_le (best i (by omega)) worse
  have upper : orbit x t<2^M := Nat.lt_of_le_of_lt (recd 0 (by omega)) small
  have early : t≤107*M := by
    have pb := best 0 (by omega)
    simp only [P,orbit_zero,Nat.pow_zero,Nat.one_mul] at pb
    have h := Nat.lt_of_le_of_lt (Nat.le_trans
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos (n:=107) pos)) pb)
      (Nat.pow_lt_pow_left small (by decide))
    rw [←Nat.pow_mul,Nat.mul_comm M] at h
    exact Nat.le_of_lt ((Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp h)
  refine ⟨t,early,fun i lt => recd i (by omega),floor,upper,?_⟩
  apply Nat.le_of_not_gt
  intro low
  have width := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (Nat.lt_of_le_of_lt floor upper)
  have wrong := best (t+8*L) (by omega)
  simp only [P,Nat.pow_add,orbit_add, Nat.mul_assoc] at wrong
  exact Nat.not_lt_of_le wrong
    (Nat.mul_lt_mul_of_pos_left (record_price_drop _ _ floor low) (Nat.two_pow_pos _))

private theorem record_sum_cap (B D : Nat) (f : Nat → List Nat) (Z : List Nat)
    (cap : ∀ z∈Z, (f z).length*D ≤ B) :
    (Z.flatMap f).length*D ≤ Z.length*B := by
  induction Z with
  | nil => simp
  | cons z zs ih =>
    rw [List.flatMap_cons,List.length_append,Nat.add_mul,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (ih (fun u hu => cap u (by simp [hu]))) (cap z (by simp))

private theorem record_count_cover (X : List Nat) (nd : X.Nodup)
    (Z : List Nat) (P : Nat → Nat → Prop) (B D : Nat)
    (cover : ∀ x∈X, ∃ z∈Z, P x z)
    (cap : ∀ z∈Z, ∀ U : List Nat, U.Nodup → U ⊆ X →
      (∀ x∈U, P x z) → U.length*D≤B) :
    X.length*D ≤ Z.length*B := by
  classical
  let f (z : Nat) := X.filter (fun x => decide (P x z))
  have sub : X ⊆ Z.flatMap f := by
    intro x h
    obtain ⟨z,m,p⟩ := cover x h
    exact List.mem_flatMap.mpr ⟨z,m,by simp [f,h,p]⟩
  apply Nat.le_trans (Nat.mul_le_mul_right _ (nd.length_le_of_subset sub))
  apply record_sum_cap
  intro z m
  exact cap z m (f z) (nd.filter _) (List.filter_sublist.subset)
    (fun x mem => of_decide_eq_true (List.mem_filter.mp mem).2)

private theorem record_labels (h L : Nat) (fit : 8*L≤h) :
    ∃ Z : List Nat, Z.length*8192^L ≤ 2^h*6561^L ∧
      ∀ y, 2^h≤y → y<2^(h+1) → 5*L≤kOfBlock (parityBlock y (8*L)) → y∈Z := by
  let d := 8*L
  let start (j : Nat) := 2^h+2^d*j
  let f (j : Nat) := ((List.range (2^d)).filter (fun a =>
    decide (5*L≤kOfBlock (parityBlock (start j+a) d)))).map (fun a => start j+a)
  have size : 2^(h-d)*2^d=2^h := by rw [←Nat.pow_add,Nat.sub_add_cancel fit]
  let Z := List.range (2^(h-d))
  refine ⟨Z.flatMap f, ?_, ?_⟩
  · have c (z : Nat) (_ : z∈Z) : (f z).length*8192^L ≤ 256^L*6561^L := by
      have price := five_eighths_candidate_fraction (start z) L
      simp only [prefixCandidateCount,List.filter_map,List.length_map] at price
      simpa only [f,d,List.length_map,Function.comp_def] using price
    have charge := record_sum_cap _ _ _ _ c
    rw [show Z.length=2^(h-d) by simp [Z],←Nat.mul_assoc,
      show 256^L=2^d from (Nat.pow_mul 2 8 L).symm,size] at charge
    exact charge
  · intro y lo hi rich
    let j := (y-2^h)/2^d
    let a := (y-2^h)%2^d
    have ja : start j+a=y := by
      unfold start a j
      rw [Nat.add_assoc,Nat.div_add_mod]
      omega
    have jm : j∈Z := by
      apply List.mem_range.mpr
      apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
      rw [size]
      rw [Nat.pow_succ] at hi
      omega
    refine List.mem_flatMap.mpr ⟨j,jm,List.mem_map.mpr ⟨a,?_,ja⟩⟩
    exact List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos _)),
      decide_eq_true (by rw [ja]; exact rich)⟩

private theorem record_at_clocks (M L t k h : Nat) (fit : 8*L≤h) (hm : h≤M)
    (kl : k≤107*M) (X : List Nat) (nd : X.Nodup)
    (valid : ∀ x∈X, 0<x ∧ x<2^M ∧
      (∀ i, i<t → orbit x t≤orbit x i) ∧ kOfBlock (parityBlock x t)=k ∧
      2^h≤orbit x t ∧ orbit x t<2^(h+1) ∧
      5*L≤kOfBlock (parityBlock (orbit x t) (8*L))) :
    X.length*8192^L ≤ (107*M+1)*2^M*6561^L := by
  obtain ⟨Z,card,labels⟩ := record_labels h L fit
  have cover (x : Nat) (m : x∈X) : ∃ z∈Z, orbit x t=z := by
    obtain ⟨_,_,_,_,a,b,c⟩ := valid x m
    exact ⟨_,labels _ a b c,rfl⟩
  have cap (r : Nat) (_ : r∈Z) (U : List Nat) (unique : U.Nodup)
      (sub : U ⊆ X) (hit : ∀ x ∈ U, orbit x t=r) :
      U.length*2^h ≤ (107*M+1)*2^M := by
    by_cases empty : U=[]
    · simp [empty]
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil U empty
    have a := (valid x (sub hx)).2.2.2.2.1
    rw [hit x hx] at a
    have rp := Nat.lt_of_lt_of_le (Nat.two_pow_pos h) a
    have cardU := record_source_count (2^M) r t k rp U unique (by
      intro z m
      obtain ⟨zp,zh,low,rank,_⟩ := valid z (sub m)
      exact ⟨zp,Nat.le_of_lt zh,hit z m,rank,by rw [←hit z m]; exact low⟩)
    have scale := Nat.mul_le_mul_right (2^h) cardU
    rw [Nat.add_mul,Nat.one_mul] at scale
    rw [Nat.add_mul,Nat.one_mul]
    have div : k*2^M/(3*r)*2^h≤107*M*2^M := calc
      _ ≤ k*2^M/(3*r)*(3*r) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ k*2^M := Nat.div_mul_le_self _ _
      _ ≤ _ := Nat.mul_le_mul_right _ kl
    have pow := Nat.pow_le_pow_right (by decide : 0<2) hm
    omega
  have total := record_count_cover X nd Z _ _ _ cover cap
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos h)
  calc
    _ = X.length*2^h*8192^L := by ac_rfl
    _ ≤ Z.length*((107*M+1)*2^M)*8192^L := Nat.mul_le_mul_right _ total
    _ = (107*M+1)*2^M*(Z.length*8192^L) := by ac_rfl
    _ ≤ (107*M+1)*2^M*(2^h*6561^L) := Nat.mul_le_mul_left _ card
    _ = _ := by ac_rfl

theorem record_passage_power (M L : Nat) (X : List Nat) (nd : X.Nodup)
    (slow : ∀ x∈X, x<2^M ∧ ∀ i, i≤108*M → 2^(8*L)≤orbit x i) :
    X.length*8192^L ≤ (107*M+1)^3*M*2^M*6561^L := by
  let R (x t : Nat) := (∀ i, i<t → orbit x t≤orbit x i) ∧
    2^(8*L)≤orbit x t ∧ orbit x t<2^M ∧
    5*L≤kOfBlock (parityBlock (orbit x t) (8*L))
  let C := (107*M+1)*2^M*6561^L
  let clocks := List.range (107*M+1)
  have size : clocks.length=107*M+1 := List.length_range
  have witnesses (x : Nat) (m : x∈X) : ∃ t∈clocks, R x t := by
    obtain ⟨t,tm,h⟩ := record_rich_witness x M L (slow x m).1 (slow x m).2
    exact ⟨t,List.mem_range.mpr (by omega),h⟩
  have ranks (x t : Nat) : kOfBlock (parityBlock x t)≤t := by
    induction t with
    | zero => exact Nat.le_refl _
    | succ t ih => rw [parityBlock_odd_count_succ]; split <;> omega
  suffices X.length*8192^L ≤ clocks.length*(clocks.length*((List.range M).length*C)) by
    rw [size,List.length_range] at this
    unfold C at this
    rw [show (107*M+1)^3=(107*M+1)*(107*M+1)*(107*M+1) by
      rw [Nat.pow_succ,Nat.pow_two]]
    exact Nat.le_trans this (Nat.le_of_eq (by ac_rfl))
  apply record_count_cover X nd clocks R _ _ witnesses
  intro t tm Y ny sy record
  have ht := List.mem_range.mp tm
  apply record_count_cover Y ny clocks (fun x k => kOfBlock (parityBlock x t)=k)
    _ _ (fun x _ => ⟨_,List.mem_range.mpr (Nat.lt_of_le_of_lt (ranks x t) ht),rfl⟩)
  intro k km Z nz sz rank
  have hk := List.mem_range.mp km
  have band (x : Nat) (xm : x∈Z) :
      ∃ h∈List.range M, 8*L≤h ∧ 2^h≤orbit x t ∧ orbit x t<2^(h+1) := by
    obtain ⟨_,lo,hi,_⟩ := record x (sz xm)
    have below := Nat.log2_self_le (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) lo))
    have above : orbit x t<2^((orbit x t).log2+1) := Nat.lt_log2_self
    have order := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (Nat.lt_of_le_of_lt lo above)
    exact ⟨_,List.mem_range.mpr ((Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
      (Nat.lt_of_le_of_lt below hi)),by omega,below,above⟩
  apply record_count_cover Z nz (List.range M) _ _ _ band
  intro h hm U nu su bound
  by_cases empty : U=[]
  · simp [empty]
  obtain ⟨y,ym⟩ := List.exists_mem_of_ne_nil U empty
  apply record_at_clocks M L t k h (bound y ym).1 (Nat.le_of_lt (List.mem_range.mp hm))
    (by omega) U nu
  intro x xm
  obtain ⟨a,b⟩ := slow x (sy (sz (su xm)))
  have xp : 0<x := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) (b 0 (by omega))
  obtain ⟨r,_,_,rich⟩ := record x (sz (su xm))
  exact ⟨xp,a,r,rank x (su xm),(bound x xm).2.1,(bound x xm).2.2,rich⟩

theorem record_polylog_floor (M : Nat) (mp : 0<M) (X : List Nat) (nd : X.Nodup)
    (slow : ∀ x∈X, x<2^M ∧ ∀ i, i≤108*M → M^256≤orbit x i) :
    X.length*M^6 ≤ 2^31*2^M := by
  let m := M.log2
  have lower : 2^m≤M := Nat.log2_self_le (by omega)
  have upper : M≤2^(m+1) := Nat.le_of_lt Nat.lt_log2_self
  have floor : 2^(8*(32*m)) ≤ M^256 := by
    rw [show 8*(32*m)=m*256 by omega,Nat.pow_mul]
    exact Nat.pow_le_pow_left lower _
  have bound := record_passage_power M (32*m) X nd
    (fun x mem => ⟨(slow x mem).1,fun i hi => Nat.le_trans floor ((slow x mem).2 _ hi)⟩)
  have pay : 2^(10*m)*6561^(32*m)≤8192^(32*m) := by
    rw [Nat.pow_mul,Nat.pow_mul,Nat.pow_mul,←Nat.mul_pow]
    exact Nat.pow_le_pow_left (by decide +kernel) _
  have cost : (107*M+1)^3*M*M^6 ≤ 2^31*2^(10*m) := calc
    _ ≤ (108*M)^3*M*M^6 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _))
    _ = 108^3*M^10 := by
      rw [Nat.mul_pow, Nat.mul_assoc (108^3) (M^3) M,←Nat.pow_succ, Nat.mul_assoc,←Nat.pow_add]
    _ ≤ 2^21*(2^(m+1))^10 := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left upper _)
    _ = _ := by
      rw [←Nat.pow_mul,←Nat.pow_add,←Nat.pow_add,show 21+(m+1)*10=31+10*m by omega]
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n:=32*m) (by decide : 0<8192))
  calc
    _ = X.length*8192^(32*m)*M^6 := by ac_rfl
    _ ≤ (107*M+1)^3*M*2^M*6561^(32*m)*M^6 := Nat.mul_le_mul_right _ bound
    _ = (107*M+1)^3*M*M^6*(2^M*6561^(32*m)) := by ac_rfl
    _ ≤ 2^31*2^(10*m)*(2^M*6561^(32*m)) := Nat.mul_le_mul_right _ cost
    _ = 2^31*2^M*(2^(10*m)*6561^(32*m)) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ pay

private theorem record_short_rank (x t : Nat) :
    kOfBlock (parityBlock x t) ≤ t := by
  induction t with
  | zero => exact Nat.le_refl _
  | succ t ih => rw [parityBlock_odd_count_succ]; split <;> omega

theorem record_shell_rank (x y r t : Nat) (xp : 0<x) (yp : 0<y)
    (xy : x≤2*y) (yx : y≤2*x) (short : t<r)
    (rx : orbit x t=r) (ry : orbit y t=r)
    (lx : ∀ i, i<t → r≤orbit x i) (ly : ∀ i, i<t → r≤orbit y i) :
    kOfBlock (parityBlock x t)=kOfBlock (parityBlock y t) := by
  have side (a b : Nat) (ap : 0<a) (ab : a≤2*b) (ra : orbit a t=r)
      (rb : orbit b t=r) (la : ∀ i, i<t → r≤orbit a i) :
      kOfBlock (parityBlock b t)≤kOfBlock (parityBlock a t) := by
    apply Nat.le_of_not_gt
    intro lt
    have d := record_affine_cost a t ap (by rwa [ra])
    rw [ra] at d
    have f := affine_block_identity b t
    rw [rb] at f
    have low : 3*(3^kOfBlock (parityBlock a t)*a) ≤ 2*(2^t*r) := calc
      _ = 3^(kOfBlock (parityBlock a t)+1)*a := by rw [Nat.pow_succ']; ac_rfl
      _ ≤ 3^kOfBlock (parityBlock b t)*(2*b) :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<3) lt) ab
      _ = 2*(3^kOfBlock (parityBlock b t)*b) := by ac_rfl
      _ ≤ 2*(2^t*r) := Nat.mul_le_mul_left _ (by omega)
    have h := Nat.mul_lt_mul_of_pos_left
      (Nat.lt_of_le_of_lt (record_short_rank a t) short) (Nat.two_pow_pos t)
    rw [Nat.mul_comm (2^t) (kOfBlock _)] at h
    omega
  exact Nat.le_antisymm (side y x yp yx ry rx ly) (side x y xp xy rx ry lx)

theorem record_shell_deadline (X r T : Nat) (short : T<r)
    (L : List Nat) (nd : L.Nodup)
    (valid : ∀ x∈L, X<2*x ∧ x≤X ∧ ∃ t, t≤T ∧ orbit x t=r ∧
      ∀ i, i<t → r≤orbit x i) :
    L.length ≤ (T+1)*(1+T*X/(3*r)) := by
  let P (x t : Nat) := orbit x t=r ∧ ∀ i, i<t → r≤orbit x i
  have cov (x : Nat) (m : x∈L) : ∃ t∈List.range (T+1), P x t := by
    obtain ⟨_,_,t,ht,rest⟩ := valid x m
    exact ⟨t,List.mem_range.mpr (by omega),rest⟩
  suffices L.length*1 ≤ (List.range (T+1)).length*(1+T*X/(3*r)) by simpa
  apply record_count_cover L nd _ P _ _ cov
  intro t tm U nu sub same
  rw [Nat.mul_one]
  have early := List.mem_range.mp tm
  by_cases empty : U=[]
  · simp [empty]
  obtain ⟨a,ma⟩ := List.exists_mem_of_ne_nil U empty
  obtain ⟨al,ah,_⟩ := valid a (sub ma)
  obtain ⟨ar,low⟩ := same a ma
  let k := kOfBlock (parityBlock a t)
  have kt : k≤T := Nat.le_trans (record_short_rank a t) (by omega)
  apply Nat.le_trans _ (Nat.add_le_add_left
    (Nat.div_le_div_right (Nat.mul_le_mul_right X kt)) 1)
  apply record_source_count X r t k (by omega) U nu
  intro x mx
  obtain ⟨xl,xh,_⟩ := valid x (sub mx)
  obtain ⟨xr,lx⟩ := same x mx
  exact ⟨by omega,xh,xr,record_shell_rank x a r t (by omega) (by omega)
    (by omega) (by omega) (by omega) xr ar lx low,lx⟩

end CollatzResearch

#print axioms CollatzResearch.record_passage_power
#print axioms CollatzResearch.record_polylog_floor
#print axioms CollatzResearch.record_shell_deadline
