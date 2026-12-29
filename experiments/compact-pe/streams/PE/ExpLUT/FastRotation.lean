import PE.ExpLUT.FFTControl
import PE.ExpLUT.BitPlanes
import PE.ExpLUT.StreamRoute
import PE.ExpLUT.Impl.Red.Blocks

/-!
# Two masks for the stable rotation in a merge

Sample a single doubling register at rounds w and w-h. Store columns,
backward shifts and powers at twice their natural value. For a bounded
difference x-y the low bit of 1+2(x-y) tests y ≤ x, since q is odd.
This avoids reading any high digit in the flat scan.
-/

noncomputable section
set_option linter.overlappingInstances false
namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.FastRotation
open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Dim Stripes Stripes.Grid
open Sweep (Bounds)
open StreamRoute (twiddleShift suffix prefixMask)
open SigabaNeo.ComponentMachines.ExpLUTRed (div_mod_succ)

variable {D : Dims} {κ r R v w h i j : ℕ} {p : Plan} {e : Env} {s t : Bank D}

def direct (w h : ℕ) := suffix (2^w) (twiddleShift w h 0 false)
def wrap (w h : ℕ) := prefixMask (2^w) (twiddleShift w h 0 false)

private def delta (w h row : ℕ) := twiddleShift w h 0 false row % 2^w

private theorem delta_eq (hw : h ≤ w) (j : ℕ) :
    delta w h j = if j % 2^h = 0 then 0 else 2^w - 2^(w-h) * (j % 2^h) := by
  have prod : 2^(w-h) * 2^h = 2^w := by rw [← pow_add, Nat.sub_add_cancel hw]
  have lt := Nat.mul_lt_mul_of_pos_left (Nat.mod_lt j (Nat.two_pow_pos h)) (Nat.two_pow_pos (w-h))
  rw [prod] at lt
  simp only [delta,twiddleShift,Bool.false_eq_true,ite_false,StreamRoute.backward,
    RotatePlanes.shifts,RotatePlanes.field,pow_zero,Nat.div_one,Nat.mod_eq_of_lt lt]
  split
  · simp_all only [mul_zero,Nat.sub_zero,Nat.mod_self]
  · have : 0 < 2^(w-h)*(j%2^h) := Nat.mul_pos (Nat.two_pow_pos _) (by omega)
    exact Nat.mod_eq_of_lt (by omega)

private theorem cast_test {x y : ℕ} (hx : x < D.q) (hy : y < D.q) :
    (x : ZMod D.q) - y = 0 ↔ x = y := by
  rw [sub_eq_zero]
  refine ⟨fun he => ?_, fun he => by rw [he]⟩
  have hv := congrArg ZMod.val he
  rwa [ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy] at hv

private theorem delta_succ (hw : h ≤ w) (hq : 2^w < D.q) (j : ℕ) :
    (if (delta w h j : ZMod D.q) = 0 then (↑(2^w : ℕ) : ZMod D.q) else ↑(delta w h j)) -
      ↑(2^(w-h) : ℕ) = ↑(delta w h (j+1)) := by
  have prod : 2^(w-h) * 2^h = 2^w := by rw [← pow_add, Nat.sub_add_cancel hw]
  have hm := Nat.two_pow_pos h
  have hj := Nat.mod_lt j hm
  have lt := Nat.mul_lt_mul_of_pos_left hj (Nat.two_pow_pos (w-h))
  rw [prod] at lt
  have test : (delta w h j : ZMod D.q) = 0 ↔ delta w h j = 0 := by
    simpa [delta] using cast_test (D := D) ((Nat.mod_lt _ (Nat.two_pow_pos w)).trans hq :
      delta w h j < D.q) (show 0 < D.q by omega)
  have sel : (if (delta w h j : ZMod D.q) = 0 then (↑(2^w : ℕ) : ZMod D.q) else ↑(delta w h j)) =
      ↑(2^w - 2^(w-h)*(j%2^h) : ℕ) := by
    rw [if_congr test rfl rfl,delta_eq hw]
    split_ifs <;> simp_all; omega
  rw [sel]
  have le := Nat.mul_le_mul_left (2^(w-h)) hj
  rw [prod,Nat.mul_succ] at le
  rw [← Nat.cast_sub (by omega : 2^(w-h) ≤ 2^w - 2^(w-h)*(j%2^h)),
    Nat.sub_sub,← Nat.mul_succ,delta_eq hw]
  obtain ⟨last,more⟩ := div_mod_succ (j := j) hm
  by_cases hz : j % 2^h = 2^h - 1
  · rw [(last hz).2,ite_eq_left rfl,show (j%2^h).succ = 2^h by omega,prod,Nat.sub_self]
  · rw [(more hz).2,ite_eq_right (by omega)]

private theorem compare_bit (b : Bounds D p e r R v) {x y : ℕ}
    (hx : x < 2^R) (hy : y < 2^R) :
    (slice 1 0 ((1 - 2*(y : ZMod D.q) + 2*x).val) : ZMod D.q) =
      ↑(decide (y ≤ x)).toNat := by
  have room := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show R+1+1 ≤ D.K by have := b.small; omega)
  rw [pow_succ,pow_succ] at room
  have hq : 4*2^R ≤ D.q+1 := by unfold Dims.q; omega
  have odd : D.q % 2 = 1 := by
    have pos := D.K_pos
    have split : 2^D.K = 2^(D.K-1)*2 := by
      rw [← pow_succ,Nat.sub_add_cancel pos]
    unfold Dims.q
    rw [split]
    have := Nat.two_pow_pos (D.K-1)
    omega
  have low (n : ℕ) (hn : n < D.q) : slice 1 0 (n : ZMod D.q).val = n%2 := by
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt hn]
    simp [slice]
  by_cases hle : y ≤ x
  · have eq : 1-2*(y : ZMod D.q)+2*x = ↑(1+2*x-2*y : ℕ) := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [eq,low _ (by omega),decide_eq_true hle,show (1+2*x-2*y)%2 = 1 by omega]
    rfl
  · have eq : 1-2*(y : ZMod D.q)+2*x = ↑(D.q+1+2*x-2*y : ℕ) := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      rw [ZMod.natCast_self]
      ring
    rw [eq,low _ (by omega),decide_eq_false hle,show (D.q+1+2*x-2*y)%2 = 0 by omega]
    rfl

/-- The same counter supplies the column and, after subtraction, the
negative of the reflected column. Both comparisons include equality. -/
private theorem reads (b : Bounds D p e r R v) (hr : w ≤ R) (h : ℕ) (i : ℕ) :
    let c := (2 * ↑(i % 2^w) : ZMod D.q)
    let a := (1 : ZMod D.q) - 2 * ↑(delta w h (i / 2^w))
    (slice 1 0 (a+c).val : ZMod D.q) = BitPlanes.mask D (direct w h) i ∧
    (slice 1 0 (a-(c+2-2*↑(2^w : ℕ))).val : ZMod D.q) = BitPlanes.mask D (wrap w h) i := by
  have hc := Nat.mod_lt i (Nat.two_pow_pos w)
  have hd : delta w h (i / 2^w) < 2^w := Nat.mod_lt _ (Nat.two_pow_pos w)
  have hm := Nat.pow_le_pow_right (by decide : 0 < 2) hr
  refine ⟨compare_bit b (hc.trans_le hm) (hd.trans_le hm),?_⟩
  have eq : ∀ a : ZMod D.q, a - (2*↑(i % 2^w) + 2 - 2*↑(2^w : ℕ)) =
      a + 2*↑(2^w - (i%2^w+1) : ℕ) := by
    intro a
    rw [Nat.cast_sub hc,Nat.cast_succ]
    ring
  rw [eq,compare_bit b (show 2^w - (i%2^w+1) < 2^R by omega) (hd.trans_le hm)]
  change _ = (↑(decide (i % 2^w + delta w h (i / 2^w) < 2^w)).toNat : ZMod D.q)
  simp only [show (delta w h (i/2^w) ≤ 2^w-(i%2^w+1)) =
    (i%2^w + delta w h (i/2^w) < 2^w) by apply propext; omega]

private theorem next (hw : h ≤ w) (hq : 2^w < D.q) (i : ℕ) :
    let c : ZMod D.q := ↑(i % 2^w)
    let d : ZMod D.q := ↑(delta w h (i / 2^w))
    let m : ZMod D.q := ↑(2^w : ℕ)
    let test := c+1-m
    (if test = 0 then test else c+1) = ↑((i+1) % 2^w) ∧
    (if test = 0 then (if d = 0 then m else d) - ↑(2^(w-h) : ℕ) else d) =
      ↑(delta w h ((i+1) / 2^w)) := by
  dsimp only
  have hm := Nat.two_pow_pos w
  have hc := Nat.mod_lt i hm
  have test : (↑(i%2^w) + 1 - ↑(2^w : ℕ) : ZMod D.q) = 0 ↔ i%2^w = 2^w-1 := by
    rw [← Nat.cast_one (R := ZMod D.q),← Nat.cast_add,cast_test (by omega) hq]
    omega
  obtain ⟨last,more⟩ := div_mod_succ (j := i) hm
  by_cases hz : i % 2^w = 2^w-1
  · rw [ite_eq_left (test.mpr hz),ite_eq_left (test.mpr hz),(last hz).1,(last hz).2,
      Nat.cast_zero,test.mpr hz]
    exact ⟨rfl,delta_succ hw hq _⟩
  · rw [ite_eq_right (mt test.mp hz),ite_eq_right (mt test.mp hz),(more hz).1,(more hz).2,
      Nat.cast_add,Nat.cast_one]
    exact ⟨rfl,rfl⟩

private theorem twice_zero (x : ZMod D.q) : 2*x = 0 ↔ x = 0 := by
  have inv : (2 : ZMod D.q)^(D.K-1)*2 = 1 := by
    simpa using half_even D 2
  refine ⟨fun eq => ?_, fun eq => by rw [eq,mul_zero]⟩
  rw [← one_mul x,← inv,mul_assoc,eq,mul_zero]

private theorem twice_next (hw : h ≤ w) (hq : 2^w < D.q) (i : ℕ) :
    let c : ZMod D.q := 2 * ↑(i % 2^w)
    let d : ZMod D.q := 2 * ↑(delta w h (i / 2^w))
    let m : ZMod D.q := 2 * ↑(2^w : ℕ)
    let test := c+2-m
    (if test = 0 then test else c+2) = 2 * ↑((i+1) % 2^w) ∧
    (if test = 0 then (if d = 0 then m else d) - 2 * ↑(2^(w-h) : ℕ) else d) =
      2 * ↑(delta w h ((i+1) / 2^w)) := by
  have hn := next hw hq i
  have test : ∀ x y : ZMod D.q, 2*x + 2 - 2*y = 0 ↔ x+1-y = 0 := by
    intro x y
    rw [← twice_zero (x+1-y),mul_sub,mul_add,mul_one]
  constructor
  · simpa only [mul_ite,mul_sub,mul_add,mul_one,test] using congrArg (fun z : ZMod D.q => 2*z) hn.1
  · simpa only [mul_ite,mul_sub,mul_add,mul_one,test,twice_zero] using congrArg (fun z : ZMod D.q => 2*z) hn.2

/-! ## Scalar setup -/

def grow : Node := .seq [
  add (ptr "A") (ptr "A") (ptr "A"),
  sub (ptr "Q") (ptr "Q") (ptr "U"),
  sub (ptr "H") (ptr "H") (ptr "U"),
  .select (ptr "L") (ptr "Q") (ptr "L") (ptr "A"),
  .select (ptr "stride") (ptr "H") (ptr "stride") (ptr "A")]

def powers : Node := .seq [
  add (ptr "B") (ptr "U") (ptr "U"),
  .copy (ptr "A") (ptr "B") 1,
  .copy (ptr "L") (ptr "B") 1,
  .copy (ptr "stride") (ptr "B") 1,
  .copy (ptr "Q") (ptr "period") 1,
  sub (ptr "H") (ptr "period") (ptr "mid"),
  .loop "scaleBit" "lgF" grow]

def scalars := ["B","Q","H","L","stride","A","J"]
def changes := "direct" :: "wrap" :: scalars

private theorem put_away (hi : i ≠ 0) (s : Bank D) (b x : String) (z : ZMod D.q) :
    put s b 0 z x i = s x i := by
  by_cases he : x = b <;> simp [put,he,hi]

private def Frame (s t : Bank D) : Prop :=
  ∀ x i, x ∉ scalars ∨ i ≠ 0 → t x i = s x i

private def sample (j n : ℕ) := if j < n then 0 else n

private theorem capture {n : ℕ} (hn : n < D.q) (hj : j+1 < D.q) :
    (if (↑n - ↑j - 1 : ZMod D.q) = 0 then 2 * (2 : ZMod D.q)^(j+1)
      else 2 * 2^sample j n) = 2 * 2^sample (j+1) n := by
  rw [sub_sub,← Nat.cast_one (R := ZMod D.q),← Nat.cast_add,
    if_congr (cast_test hn hj) rfl rfl]
  by_cases eq : n = j+1
  · simp [eq,sample]
  · rw [ite_eq_right eq]
    congr 2
    unfold sample
    split_ifs <;> omega

private structure PowerState (s t : Bank D) (w h j : ℕ) : Prop where
  frame : Frame s t
  two : t "B" 0 = 2
  power : t "A" 0 = 2 * (2 : ZMod D.q)^j
  width : t "L" 0 = 2 * (2 : ZMod D.q)^sample j w
  stride : t "stride" 0 = 2 * (2 : ZMod D.q)^sample j (w-h)
  count : t "Q" 0 = (w : ZMod D.q) - j
  count' : t "H" 0 = (↑(w-h : ℕ) : ZMod D.q) - j

set_option maxHeartbeats 800000 in
private theorem grow_run (hk : e "K" = D.K) (hu : s "U" 0 = 1)
    (hw : w < D.q) (hj : j+1 < D.q) (st : PowerState s t w h j) :
    ∃ u, Runs D κ p e grow t u ∧ PowerState s u w h (j+1) := by
  have fb : FitsRef D κ p e (ptr "A") := local_fits (by decide)
  have fl : FitsRef D κ p e (ptr "L") := local_fits (by decide)
  have fq : FitsRef D κ p e (ptr "Q") := local_fits (by decide)
  have fh : FitsRef D κ p e (ptr "H") := local_fits (by decide)
  have fs : FitsRef D κ p e (ptr "stride") := local_fits (by decide)
  have fu : FitsRef D κ p e (ptr "U") := local_fits (by decide)
  have unit : t "U" 0 = 1 := (st.frame _ _ (.inl (by decide))).trans hu
  let a := put t "A" 0 (t "A" 0 + t "A" 0)
  let b := put a "Q" 0 (a "Q" 0 - a "U" 0)
  let c := put b "H" 0 (b "H" 0 - b "U" 0)
  let d := put c "L" 0 (if c "Q" 0 = 0 then c "A" 0 else c "L" 0)
  let u := put d "stride" 0 (if d "H" 0 = 0 then d "A" 0 else d "stride" 0)
  have ra : Runs D κ p e (add (ptr "A") (ptr "A") (ptr "A")) t a := Runs.add hk fb fb fb
  have rb : Runs D κ p e (sub (ptr "Q") (ptr "Q") (ptr "U")) a b := Runs.sub hk fq fq fu
  have rc : Runs D κ p e (sub (ptr "H") (ptr "H") (ptr "U")) b c := Runs.sub hk fh fh fu
  have rd : Runs D κ p e (.select (ptr "L") (ptr "Q") (ptr "L") (ptr "A")) c d :=
    Runs.sel fl fq fl fb
  have ru : Runs D κ p e (.select (ptr "stride") (ptr "H") (ptr "stride") (ptr "A")) d u :=
    Runs.sel fs fh fs fb
  refine ⟨u,.cons ra (.cons rb (.cons rc (.cons rd (.cons ru .nil)))),?_,?_,?_,?_,?_,?_,?_⟩
  · intro x i hx
    have old := st.frame x i hx
    rcases hx with hx | hx
    · simp [scalars] at hx
      simp [u,d,c,b,a,put,hx,old]
    · simp only [u,d,c,b,a,put_away hx,old]
  · simp [u,d,c,b,a,put,st.two]
  · simp [u,d,c,b,a,put,st.power,pow_succ,mul_two,mul_add]
  · simpa [u,d,c,b,a,put,st.count,unit,st.power,st.width,pow_succ,mul_two,mul_add] using capture hw hj
  · simpa [u,d,c,b,a,put,st.count',unit,st.power,st.stride,pow_succ,mul_two,mul_add] using
      capture (show w-h < D.q by omega) hj
  · simp [u,d,c,b,a,put,st.count,unit,sub_sub]
  · simp [u,d,c,b,a,put,st.count',unit,sub_sub]

private structure Ready (t : Bank D) (R w h : ℕ) : Prop where
  unit : t "U" 0 = 1
  two : t "B" 0 = 2
  width : t "L" 0 = 2 * ↑(2^w : ℕ)
  stride : t "stride" 0 = 2 * ↑(2^(w-h) : ℕ)

set_option maxHeartbeats 600000 in
private theorem powers_run (b : Bounds D p e r R v) (hw : h ≤ w) (hr : w ≤ R)
    (hu : s "U" 0 = 1) (period : s "period" 0 = ↑w) (mid : s "mid" 0 = ↑h) :
    ∃ t, Runs D κ p e powers s t ∧ Frame s t ∧ Ready t R w h := by
  have fb : FitsRef D κ p e (ptr "B") := local_fits (by decide)
  have fl : FitsRef D κ p e (ptr "L") := local_fits (by decide)
  have fq : FitsRef D κ p e (ptr "Q") := local_fits (by decide)
  have fh : FitsRef D κ p e (ptr "H") := local_fits (by decide)
  have fs : FitsRef D κ p e (ptr "stride") := local_fits (by decide)
  have fu : FitsRef D κ p e (ptr "U") := local_fits (by decide)
  have fp : FitsRef D κ p e (ptr "period") := local_fits (by decide)
  have fm : FitsRef D κ p e (ptr "mid") := local_fits (by decide)
  have fa : FitsRef D κ p e (ptr "A") := local_fits (by decide)
  let y := put s "B" 0 (s "U" 0 + s "U" 0)
  let a := put y "A" 0 (y "B" 0)
  let c := put a "L" 0 (a "B" 0)
  let d := put c "stride" 0 (c "B" 0)
  let f := put d "Q" 0 (d "period" 0)
  let g := put f "H" 0 (f "period" 0 - f "mid" 0)
  have ry : Runs D κ p e (add (ptr "B") (ptr "U") (ptr "U")) s y := Runs.add b.k fb fu fu
  have ra : Runs D κ p e (.copy (ptr "A") (ptr "B") 1) y a := Runs.copy_one fa fb
  have rc : Runs D κ p e (.copy (ptr "L") (ptr "B") 1) a c := Runs.copy_one fl fb
  have rd : Runs D κ p e (.copy (ptr "stride") (ptr "B") 1) c d := Runs.copy_one fs fb
  have rf : Runs D κ p e (.copy (ptr "Q") (ptr "period") 1) d f := Runs.copy_one fq fp
  have rg : Runs D κ p e (sub (ptr "H") (ptr "period") (ptr "mid")) f g := Runs.sub b.k fh fp fm
  have init : PowerState s g w h 0 := by
    have z (n : ℕ) : sample 0 n = 0 := by unfold sample; split <;> omega
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
    · intro x i hx
      rcases hx with hx|hx
      · simp [scalars] at hx
        simp [g,f,d,c,a,y,put,hx]
      · simp only [g,f,d,c,a,y,put_away hx]
    · norm_num [g,f,d,c,a,y,put,hu]
    · norm_num [g,f,d,c,a,y,put,hu]
    · norm_num [g,f,d,c,a,y,put,hu,z]
    · norm_num [g,f,d,c,a,y,put,hu,z]
    · simp [g,f,d,c,a,y,put,period]
    · simp [g,f,d,c,a,y,put,period,mid,Nat.cast_sub hw]
  have hq : R < D.q := Nat.lt_two_pow_self.trans b.space
  obtain ⟨t,rt,st⟩ := Runs.loop_inv (κ := κ) (p := p) (i := "scaleBit")
    (I := fun j u => PowerState s u w h j) (sz := "lgF") b.address init (fun j hj _ st =>
      grow_run (b.bind "scaleBit" j).k hu (hr.trans_lt hq) (lt_of_le_of_lt hj hq) st)
  refine ⟨t,.cons ry (.cons ra (.cons rc (.cons rd (.cons rf (.cons rg (.cons rt .nil)))))),st.frame,
    (st.frame _ _ (.inl (by decide))).trans hu,?_,?_,?_⟩
  · exact st.two
  · simpa [sample,not_lt.mpr hr] using st.width
  · simpa [sample,show ¬ R < w-h by omega] using st.stride

/-! ## One flat scan -/

def digit (dst src : String) : Node :=
  .call ⟨WideDigit,WideDigit.tm⟩ ["K",1,0] [ptr src] [cell dst]

def step : Node := .seq [
  sub (ptr "A") (ptr "U") (ptr "H"),
  add (ptr "J") (ptr "A") (ptr "Q"),
  digit "direct" "J",
  add (ptr "Q") (ptr "Q") (ptr "B"),
  sub (ptr "J") (ptr "Q") (ptr "L"),
  sub (ptr "A") (ptr "A") (ptr "J"),
  digit "wrap" "A",
  .select (ptr "Q") (ptr "J") (ptr "Q") (ptr "J"),
  .select (ptr "A") (ptr "H") (ptr "H") (ptr "L"),
  sub (ptr "A") (ptr "A") (ptr "stride"),
  .select (ptr "H") (ptr "J") (ptr "H") (ptr "A")]

def sweep : Node := .seq [
  sub (ptr "Q") (ptr "U") (ptr "U"),
  .copy (ptr "H") (ptr "Q") 1,
  .loop "c" "F" step]

def node : Node := .seq [powers,sweep]

private theorem digit_run {dst src : String} (b : Bounds D p e r R v) (hi : i < 2^R)
    (hd : dst ∈ localNames) (hs : src ∈ localNames) {z : ZMod D.q}
    (hz : (slice 1 0 (s src 0).val : ZMod D.q) = z) :
    Runs D κ p (bindVar e "c" i) (digit dst src) s (put s dst i z) := by
  let a := bindVar e "c" i
  have idx : (cell dst).idx.eval κ a = i := by simp [cell,Index.eval,Size.eval,a,bindVar]
  have fit : FitsRef D κ p a (cell dst) := by
    unfold FitsRef
    rw [idx]
    exact ⟨hi.trans_le (b.toRoom.fits hd),by decide⟩
  have rd := Runs.bit (s := s) (i := 0) (b.bind "c" i).k fit (local_fits hs)
  rw [Stripes.set,idx,show Size.eval κ a 0 = 0 from rfl,
    show get s κ a (ptr src) = s src 0 from rfl,hz] at rd
  exact rd

private structure Cursor (s : Bank D) (R w h i : ℕ) : Prop extends Ready s R w h where
  col : s "Q" 0 = 2 * ↑(i % 2^w)
  shift : s "H" 0 = 2 * ↑(delta w h (i / 2^w))

private def Keeps (s t : Bank D) : Prop :=
  ∀ x, x ≠ "direct" → x ≠ "wrap" → ∀ j, x ∉ scalars ∨ j ≠ 0 → t x j = s x j

set_option maxHeartbeats 1500000 in
private theorem step_run (b : Bounds D p e r R v) (hw : h ≤ w) (hr : w ≤ R)
    (hi : i < 2^R) (st : Cursor s R w h i) :
    ∃ t, Runs D κ p (bindVar e "c" i) step s t ∧ Cursor t R w h (i+1) ∧ Keeps s t ∧
      t "direct" = Function.update (s "direct") i (BitPlanes.mask D (direct w h) i) ∧
      t "wrap" = Function.update (s "wrap") i (BitPlanes.mask D (wrap w h) i) := by
  let env := bindVar e "c" i
  have hk := (b.bind "c" i).k
  have fb : FitsRef D κ p env (ptr "B") := local_fits (by decide)
  have fl : FitsRef D κ p env (ptr "L") := local_fits (by decide)
  have fq : FitsRef D κ p env (ptr "Q") := local_fits (by decide)
  have fh : FitsRef D κ p env (ptr "H") := local_fits (by decide)
  have fs : FitsRef D κ p env (ptr "stride") := local_fits (by decide)
  have fu : FitsRef D κ p env (ptr "U") := local_fits (by decide)
  have fa : FitsRef D κ p env (ptr "A") := local_fits (by decide)
  have fj : FitsRef D κ p env (ptr "J") := local_fits (by decide)
  let a := put s "A" 0 (s "U" 0 - s "H" 0)
  let c := put a "J" 0 (a "A" 0 + a "Q" 0)
  let d := put c "direct" i (BitPlanes.mask D (direct w h) i)
  let f := put d "Q" 0 (d "Q" 0 + d "B" 0)
  let g := put f "J" 0 (f "Q" 0 - f "L" 0)
  let k := put g "A" 0 (g "A" 0 - g "J" 0)
  let l := put k "wrap" i (BitPlanes.mask D (wrap w h) i)
  let m := put l "Q" 0 (if l "J" 0 = 0 then l "J" 0 else l "Q" 0)
  let n := put m "A" 0 (if m "H" 0 = 0 then m "L" 0 else m "H" 0)
  let o := put n "A" 0 (n "A" 0 - n "stride" 0)
  let t := put o "H" 0 (if o "J" 0 = 0 then o "A" 0 else o "H" 0)
  have ra : Runs D κ p env (sub (ptr "A") (ptr "U") (ptr "H")) s a := Runs.sub hk fa fu fh
  have rc : Runs D κ p env (add (ptr "J") (ptr "A") (ptr "Q")) a c := Runs.add hk fj fa fq
  have rd : Runs D κ p env (digit "direct" "J") c d := by
    apply digit_run b hi (by decide) (by decide)
    simpa [c,a,put,st.unit,st.shift,st.col] using (reads b hr h i).1
  have rf : Runs D κ p env (add (ptr "Q") (ptr "Q") (ptr "B")) d f := Runs.add hk fq fq fb
  have rg : Runs D κ p env (sub (ptr "J") (ptr "Q") (ptr "L")) f g := Runs.sub hk fj fq fl
  have rk : Runs D κ p env (sub (ptr "A") (ptr "A") (ptr "J")) g k := Runs.sub hk fa fa fj
  have rl : Runs D κ p env (digit "wrap" "A") k l := by
    apply digit_run b hi (by decide) (by decide)
    simpa [k,g,f,d,c,a,put,st.unit,st.shift,st.col,st.two,st.width] using (reads b hr h i).2
  have rm : Runs D κ p env (.select (ptr "Q") (ptr "J") (ptr "Q") (ptr "J")) l m :=
    Runs.sel fq fj fq fj
  have rn : Runs D κ p env (.select (ptr "A") (ptr "H") (ptr "H") (ptr "L")) m n :=
    Runs.sel fa fh fh fl
  have ro : Runs D κ p env (sub (ptr "A") (ptr "A") (ptr "stride")) n o := Runs.sub hk fa fa fs
  have rt : Runs D κ p env (.select (ptr "H") (ptr "J") (ptr "H") (ptr "A")) o t :=
    Runs.sel fh fj fh fa
  have inc := twice_next hw ((Nat.pow_le_pow_right (by decide : 0 < 2) hr).trans_lt b.space) i
  refine ⟨t,.cons ra (.cons rc (.cons rd (.cons rf (.cons rg (.cons rk (.cons rl
    (.cons rm (.cons rn (.cons ro (.cons rt .nil)))))))))),
    ⟨⟨?_,?_,?_,?_⟩,?_,?_⟩,?_,?_,?_⟩
  · simp [t,o,n,m,l,k,g,f,d,c,a,put,st.unit]
  · simp [t,o,n,m,l,k,g,f,d,c,a,put,st.two]
  · simp [t,o,n,m,l,k,g,f,d,c,a,put,st.width]
  · simp [t,o,n,m,l,k,g,f,d,c,a,put,st.stride]
  · simpa [t,o,n,m,l,k,g,f,d,c,a,put,st.col,st.two,st.width] using inc.1
  · simpa [t,o,n,m,l,k,g,f,d,c,a,put,st.col,st.two,st.width,st.stride,st.shift] using inc.2
  · intro x xd xw j hx
    rcases hx with hx|hx
    · simp [scalars] at hx
      simp [t,o,n,m,l,k,g,f,d,c,a,put,hx,xd,xw]
    · have skip (u : Bank D) (y : String) (hy : x ≠ y) (z : ZMod D.q) :
          put u y i z x j = u x j := by simp [put,hy]
      simp only [t,o,n,m,l,k,g,f,d,c,a,put_away hx,skip _ _ xd,skip _ _ xw]
  · simp [t,o,n,m,l,k,g,f,d,c,a,put]
  · simp [t,o,n,m,l,k,g,f,d,c,a,put]

private def Written (x y z : Mem D) (i : ℕ) : Prop :=
  ∀ j, y j = if j < i then z j else x j

private theorem Written.succ {x y z : Mem D} (a : Written x y z i) :
    Written x (Function.update y i (z i)) z (i+1) := by
  intro j
  by_cases hj : j = i
  · simp [hj]
  · rw [Function.update_of_ne hj,a j]
    split_ifs <;> first | rfl | omega

private structure State (s t : Bank D) (R w h i : ℕ) : Prop where
  cursor : Cursor t R w h i
  keeps : Keeps s t
  left : Written (s "direct") (t "direct") (BitPlanes.mask D (direct w h)) i
  right : Written (s "wrap") (t "wrap") (BitPlanes.mask D (wrap w h)) i

private theorem sweep_run (b : Bounds D p e r R v) (hw : h ≤ w) (hr : w ≤ R)
    (f : Frame s t) (a : Ready t R w h) :
    ∃ u, Runs D κ p e sweep t u ∧ State s u R w h (2^R) := by
  have fu : FitsRef D κ p e (ptr "U") := local_fits (by decide)
  have fq : FitsRef D κ p e (ptr "Q") := local_fits (by decide)
  have fh : FitsRef D κ p e (ptr "H") := local_fits (by decide)
  let c := put t "Q" 0 (t "U" 0 - t "U" 0)
  let d := put c "H" 0 (c "Q" 0)
  have rc : Runs D κ p e (sub (ptr "Q") (ptr "U") (ptr "U")) t c := Runs.sub b.k fq fu fu
  have rd : Runs D κ p e (.copy (ptr "H") (ptr "Q") 1) c d := Runs.copy_one fh fq
  have init : State s d R w h 0 := by
    refine ⟨⟨⟨?_,?_,?_,?_⟩,?_,?_⟩,?_,?_,?_⟩
    · simp [d,c,put,a.unit]
    · simp [d,c,put,a.two]
    · simp [d,c,put,a.width]
    · simp [d,c,put,a.stride]
    · simp [d,c,put]
    · simp [d,c,put,delta_eq hw]
    · intro x _ _ j hx
      have old := f x j hx
      rcases hx with hx|hx
      · simp [scalars] at hx
        simp [d,c,put,hx,old]
      · simp only [d,c,put_away hx,old]
    · intro j
      simp [d,c,put,f "direct" j (.inl (by decide))]
    · intro j
      simp [d,c,put,f "wrap" j (.inl (by decide))]
  have advance : ∀ i < 2^R, ∀ y, State s y R w h i →
      ∃ u, Runs D κ p (bindVar e "c" i) step y u ∧ State s u R w h (i+1) := by
    intro i hi y st
    obtain ⟨u,ru,cur,keep,left,right⟩ := step_run (κ := κ) b hw hr hi st.cursor
    refine ⟨u,ru,cur,?_,?_,?_⟩
    · intro x xd xw j hj
      exact (keep x xd xw j hj).trans (st.keeps x xd xw j hj)
    · rw [left]
      exact st.left.succ
    · rw [right]
      exact st.right.succ
  obtain ⟨u,ru,st⟩ := Runs.loop_inv (I := fun i u => State s u R w h i) (sz := "F") b.f init advance
  exact ⟨u,.cons rc (.cons rd (.cons ru .nil)),st⟩

/-- Only the two output prefixes and seven scalar cells may change. -/
structure Result (s t : Bank D) (R w h : ℕ) : Prop where
  frame : Preserves s t changes
  rest : ∀ x ∈ scalars, Inside (s x) (t x) 0 1
  left : Has (t "direct") 0 (2^R) (BitPlanes.mask D (direct w h))
  right : Has (t "wrap") 0 (2^R) (BitPlanes.mask D (wrap w h))
  leftTail : Inside (s "direct") (t "direct") 0 (2^R)
  rightTail : Inside (s "wrap") (t "wrap") 0 (2^R)

theorem runs_full (b : Bounds D p e r R v) (hu : s "U" 0 = 1)
    (period : s "period" 0 = ↑w) (mid : s "mid" 0 = ↑h) (hw : h ≤ w) (hr : w ≤ R) :
    ∃ t, Runs D κ p e node s t ∧ Result s t R w h := by
  obtain ⟨a,ra,fa,ready⟩ := powers_run (κ := κ) b hw hr hu period mid
  obtain ⟨t,rt,st⟩ := sweep_run (κ := κ) b hw hr fa ready
  refine ⟨t,.cons ra (.cons rt .nil),?_,?_,?_,?_,?_,?_⟩
  · intro x hx
    simp [changes] at hx
    exact funext fun j => st.keeps x hx.1 hx.2.1 j (.inl hx.2.2)
  · intro x hx j hj
    have nz : x ≠ "direct" ∧ x ≠ "wrap" := by
      constructor <;> rintro rfl <;> revert hx <;> decide
    exact st.keeps x nz.1 nz.2 j (.inr (by omega))
  · intro i hi
    rw [zero_add,st.left i,ite_eq_left hi]
  · intro i hi
    rw [zero_add,st.right i,ite_eq_left hi]
  · intro i hi
    rw [st.left i,ite_eq_right (by omega)]
  · intro i hi
    rw [st.right i,ite_eq_right (by omega)]

/-- Generate both stable routing masks. This also covers h = 0 and w = 0. -/
theorem runs (b : Bounds D p e r R v) (hu : s "U" 0 = 1)
    (period : s "period" 0 = ↑w) (mid : s "mid" 0 = ↑h) (hw : h ≤ w) (hr : w ≤ R) :
    ∃ t, Runs D κ p e node s t ∧ Preserves s t changes ∧
      Has (t "direct") 0 (2^R)
        (BitPlanes.mask D (suffix (2^w) (twiddleShift w h 0 false))) ∧
      Has (t "wrap") 0 (2^R)
        (BitPlanes.mask D (prefixMask (2^w) (twiddleShift w h 0 false))) := by
  obtain ⟨t,rt,out⟩ := runs_full (κ := κ) b hu period mid hw hr
  exact ⟨t,rt,out.frame,out.left,out.right⟩

theorem Result.words (out : Result s t R w h) (hi : i < 2^R) :
    (t "direct" i).val = (direct w h i).toNat ∧
    (t "wrap" i).val = (wrap w h i).toNat := by
  have left := out.left i hi
  have right := out.right i hi
  rw [zero_add] at left right
  rw [left,right]
  exact ⟨BitPlanes.canonical D _ _,BitPlanes.canonical D _ _⟩

/-- Read the indicator words produced by the scan. -/
def readMask (x : Mem D) (i : ℕ) : Bool := decide ((x i).val = 1)

private theorem filter_eq {f g : ℕ → Bool} {n : ℕ} (h : ∀ j < n, f j = g j) :
    (List.range n).filter f = (List.range n).filter g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ,List.filter_append,List.filter_append,ih (fun j hj => h j (by omega))]
    simp [List.filter_cons,h n (by omega)]

open StreamRoute in
private theorem route_eq {f g f' g' : ℕ → Bool} {n : ℕ} (z : ZMod D.q) (x : Mem D)
    (hf : ∀ j < n, f j = f' j) (hg : ∀ j < n, g j = g' j) (hi : i < n) :
    route z n f g x i = route z n f' g' x i := by
  unfold StreamRoute.route picked rank
  rw [hg i hi,filter_eq hf,filter_eq (fun j hj => hg j (hj.trans hi))]

open StreamRoute in
/-- Substituting the actual buffer contents in the two stream controls
gives the original merge at every allocated address, regardless of tails. -/
theorem Result.merge_at {k : ℕ} (out : Result s t R w (k+1))
    (z : ZMod D.q) (x y : Mem D) (c : RotatePlanes.Plane)
    (hw : k+1 ≤ w) (hd : k+w < R) (hi : i < 2^R) :
    fan z (2^R) (k+w) false x i +
      weave z (2^R) (readMask (t "direct")) (readMask (t "wrap"))
        (fan z (2^R) (k+w) true x) i =
      (FlatPass.exec (FlatPass.merge (2^R) w k) ((c,x),y)).1.2 i := by
  have left : ∀ j < 2^R, readMask (t "direct") j = direct w (k+1) j := by
    intro j hj
    rw [readMask,(out.words hj).1]
    cases direct w (k+1) j <;> rfl
  have right : ∀ j < 2^R, readMask (t "wrap") j = wrap w (k+1) j := by
    intro j hj
    rw [readMask,(out.words hj).2]
    cases wrap w (k+1) j <;> rfl
  rw [← StreamRoute.merge_at z x y c hw hd hi]
  let u := fan z (2^R) (k+w) true x
  have lo : ∀ j < 2^R, other (readMask (t "direct")) j = other (direct w (k+1)) j :=
    fun j hj => congrArg Bool.not (left j hj)
  have ro : ∀ j < 2^R, other (readMask (t "wrap")) j = other (wrap w (k+1)) j :=
    fun j hj => congrArg Bool.not (right j hj)
  rw [weave,right i hi,route_eq z u left right hi,route_eq z u lo ro hi]
  rfl

theorem execute {S : ℕ} {m : Type → Type} [Monad m] [Alternative m]
    [LawfulMonad m] [LawfulFailure m] {H : Handler m}
    (buf : BuffersOK S) (hc : H.coins 0 = pure [])
    (b : Bounds D p e r R v) (hu : s "U" 0 = 1)
    (period : s "period" 0 = ↑w) (mid : s "mid" 0 = ↑h) (hw : h ≤ w) (hr : w ≤ R) :
    ∃ t, Realizes S κ H p e node s t ∧ Result s t R w h := by
  obtain ⟨t,rt,out⟩ := runs_full (κ := κ) b hu period mid hw hr
  exact ⟨t,lower_runs copy_bank (binary_bank read_bank write_bank)
    (digit_bank read_bank write_bank) (select_bank read_bank write_bank) buf hc rt b.k rfl,out⟩

namespace Cost

def program (S : ℕ) : Implementation where
  name := "Stable rotation masks"
  sizes := [("K",width S),("F",Sweep.total S),("lgF",Sweep.addrBits S),
    ("choices",Sweep.bound S),("e",BitPlanes.Cost.exponent S)]
  buffers := [⟨"direct","F","K"⟩,⟨"wrap","F","K"⟩] ++
    ("U" :: "period" :: "mid" :: scalars).map fun x => ⟨x,1,"K"⟩
  algorithms := [⟨"FastRotation",["U","period","mid"],["direct","wrap"],node⟩]

set_option maxRecDepth 15000
set_option maxHeartbeats 1500000

theorem valid (S : ℕ) : (program S).Valid := by
  run_tac
    let pf ← Lean.Meta.mkEqRefl (Lean.toExpr ([] : List String))
    (← Lean.Elab.Tactic.getMainGoal).assign pf

theorem standalone {S : ℕ} (hs : 0 < S) {s : Bank (dims S κ)}
    (hu : s "U" 0 = 1) (period : s "period" 0 = ↑w) (mid : s "mid" 0 = ↑h)
    (hw : h ≤ w) (hr : w ≤ Sweep.R S κ) :
    ∃ t, Runs (dims S κ) κ (Sweep.arena S κ) ((program S).sizeEnv κ) node s t ∧
      Result s t (Sweep.R S κ) w h :=
  runs_full (Bounds.of_dims hs rfl rfl rfl rfl rfl) hu period mid hw hr

/-- The only moving references are the two output writes. -/
def expanded (F K R : Size) : Size :=
  let ar := K+(K+K+K)
  let sel := K+K+K+K
  let dig := (K+1+(0+1*0))+(K+K)
  let powerCost := ar+(K+(K+(K+(K+(ar+R*((ar+(ar+(ar+(sel+sel))))+1))))))
  let scanCost := ar+(ar+(dig+(ar+(ar+(ar+(dig+(sel+(sel+(ar+sel)))))))))
  powerCost + (ar+(K+F*(scanCost+(1+2*K+2*K))))

theorem work_expanded (S : ℕ) :
    node.work (program S) = expanded (Sweep.total S) (width S) (Sweep.addrBits S) := by
  run_tac
    let goal ← Lean.Elab.Tactic.getMainGoal
    goal.assign (← Lean.Meta.mkEqRefl (← goal.getType).appArg!)

theorem latency (S : ℕ) : node.latency (program S) = node.work (program S) := by
  run_tac
    let goal ← Lean.Elab.Tactic.getMainGoal
    goal.assign (← Lean.Meta.mkEqRefl (← goal.getType).appArg!)

theorem coins (S : ℕ) : node.coins (program S) = 0 := by
  run_tac
    let goal ← Lean.Elab.Tactic.getMainGoal
    goal.assign (← Lean.Meta.mkEqRefl (← goal.getType).appArg!)

theorem exact_work (S κ : ℕ) :
    let K := (dims S κ).K
    let F := Sweep.L S κ
    let R := Sweep.R S κ
    (node.work (program S)).evalK κ = 17*K + R*(20*K+1) + F*(46*K+3) := by
  rw [work_expanded]
  suffices ∀ F K R : Size, (expanded F K R).evalK κ =
      17*K.evalK κ + R.evalK κ*(20*K.evalK κ+1) + F.evalK κ*(46*K.evalK κ+3)
    from this (Sweep.total S) (width S) (Sweep.addrBits S)
  intro F K R
  simp only [expanded,Size.evalK,Size.eval]
  ring

private theorem overhead (hr : 8 ≤ R) : 4*(17+21*R) ≤ 3*2^R := by
  induction R,hr using Nat.le_induction with
  | base => decide
  | succ j _ ih => rw [pow_succ]; omega

theorem bounds (S κ : ℕ) :
    let K := (dims S κ).K
    let F := Sweep.L S κ
    46*F*K ≤ (node.work (program S)).evalK κ ∧
      (node.work (program S)).evalK κ ≤ 47*F*K := by
  rw [exact_work]
  let K := (dims S κ).K
  let F := Sweep.L S κ
  let R := Sweep.R S κ
  have hr : 8 ≤ R := by unfold R Sweep.R Sweep.splits; omega
  have hk : 4*R+6+1 < K := Sweep.signed_room S κ
  have h1 := Nat.mul_le_mul_right K (show 4*(17+21*R) ≤ 3*F from overhead hr)
  have h2 := Nat.mul_le_mul_left F (show 12 ≤ K by omega)
  have h3 := Nat.mul_le_mul_left R (show 1 ≤ K by omega)
  change 46*F*K ≤ 17*K+R*(20*K+1)+F*(46*K+3) ∧
    17*K+R*(20*K+1)+F*(46*K+3) ≤ 47*F*K
  ring_nf at h1 h2 h3 ⊢
  omega

/-- At positive width the extra initial doubling costs less than the
two high-digit position charges eliminated at every address. -/
theorem low_digit_saving {S : ℕ} (hs : 0 < S) (κ : ℕ) :
    let K := (dims S κ).K
    let F := Sweep.L S κ
    let R := Sweep.R S κ
    (node.work (program S)).evalK κ < 13*K + R*(20*K+1) + F*(46*K+3+4*R) := by
  let a := addr S
  let l := Nat.clog 2 (κ+1)
  have ha : 8 ≤ a := addr_lb hs
  have base (n : ℕ) (hn : 8 ≤ n) : 4*n+16 ≤ 2^n := by
    induction n,hn using Nat.le_induction with
    | base => decide
    | succ j _ ih => rw [pow_succ]; omega
  have u : unit S κ ≤ 2^(a+l) := by
    rw [pow_add]
    exact Nat.mul_le_mul (show a+16 ≤ 2^a by have := base a ha; omega)
      (Nat.le_pow_clog (by decide : 1 < 2) _)
  have v : logUnit S κ ≤ 2^(a+l) := by
    change a+16+4*l ≤ 2^(a+l)
    have := base (a+l) (by omega)
    omega
  have kf : (dims S κ).K < Sweep.L S κ := by
    have n := Nat.mul_le_mul_left 8 (Nat.mul_le_mul u v)
    rw [show 8 = 2^3 by decide,← pow_add,← pow_add] at n
    refine n.trans_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) ?_)
    unfold Sweep.R Sweep.splits
    unfold a l
    omega
  have kfr := kf.trans_le (Nat.le_mul_of_pos_right (Sweep.L S κ)
    (show 0 < Sweep.R S κ by unfold Sweep.R; omega))
  rw [exact_work]
  dsimp only
  ring_nf at kfr ⊢
  omega

theorem reported_order (S : ℕ) : (node.work (program S)).order = some ⟨3,3⟩ := by
  rw [work_expanded]
  unfold Sweep.total Sweep.addrBits Sweep.bound
  generalize addr S = n
  cases n <;> run_tac
    let goal ← Lean.Elab.Tactic.getMainGoal
    goal.assign (← Lean.Meta.mkEqRefl (← goal.getType).appArg!)

theorem order (S : ℕ) : IsTheta (node.work (program S)).evalK ⟨3,3⟩ :=
  Size.order_sound (reported_order S)

end Cost
end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.FastRotation
