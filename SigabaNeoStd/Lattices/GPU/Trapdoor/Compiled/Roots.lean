import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.RootAddress
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.RootPower
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Rows
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Region

/-! # Construction of forward and inverse NTT tables

Each active thread writes a root and a Shoup quotient. The thread at
coefficient zero also initializes the inverse degree and its quotient.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Roots

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Rows

set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

def descriptor (s : Shape) (key tag : ℕ) (m : Modulus) : Launch KeyOp :=
  Launch.grid1 .roots (Launch.blocks s.n) [s.packed,key,m.packed s.n,tag] 256 2

abbrev call (s : Shape) (key tag : ℕ) (m : Modulus) (heap : List Alloc) :=
  (descriptor s key tag m).native heap

abbrev prog (s : Shape) (key tag : ℕ) (m : Modulus) (heap : List Alloc) :
    Machine (Threads s.n 2) := (call s key tag m heap).prog roots_kernel

variable {s : Shape} {key tag : ℕ} {m : Modulus} {heap : List Alloc} {R W : Loc → Prop}

private theorem arguments (h : s.Valid) (valid : m.Valid s.n) (hk : key < 2^64)
    (ht : tag < 66) (u : Threads s.n 2) :
    let P := prog s key tag m heap
    let e := P.env u
    Load e Word.Param P.init (.sp .param) 8 524288 key ∧
    Load e Word.Param P.init (.sp .param) 4 1048576 tag ∧
    Load e Word.Param P.init (.sp .param) 8 786464 (m.mu/2^64) ∧
    Load e Word.Param P.init (.sp .param) 8 786456 (m.mu%2^64) ∧
    Load e Word.Param P.init (.sp .param) 8 786448 (m.inv s.n) ∧
    Load e Word.Param P.init (.sp .param) 8 786440 m.psi ∧
    Load e Word.Param P.init (.sp .param) 8 786432 m.p ∧
    Load e Word.Param P.init (.sp .param) 4 262148 s.n := by
  have addr : ((prog s key tag m heap).env u).locate (.sp .param) =
      (roots_kernel.vars 0).locate u.1 u.2 .param := rfl
  have hu : m.mu/2^64 < 2^64 := DoubleWord.hi_lt (Reciprocal.reciprocal_lt _)
  have hv := (inv_lt h valid).trans valid.2.1
  have hb := valid.2.2.2.2.1.trans valid.2.1
  have hn : s.n < 2^32 := by have := h.n_le; omega
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact Word.param (name:=roots_kernel.params[1].name) (o:=0) (q:=key)
      (fun _ h => h) (by unfold Env.elems; rw [addr]; rfl) (fun _ => rfl)
      (by simpa using Nat.mod_eq_of_lt hk)
  · exact Word.param (name:=roots_kernel.params[3].name) (o:=0) (q:=tag)
      (fun _ h => h) (by unfold Env.elems; rw [addr]; rfl) (fun _ => rfl)
      (by simpa using Nat.mod_eq_of_lt (show tag < 2^32 by omega))
  · exact Word.param (name:=roots_kernel.params[2].name) (o:=32) (q:=m.packed s.n)
      (fun _ h => h) (by unfold Env.elems; rw [addr]; rfl) (fun _ => rfl)
      ((pack_get 64 [m.p,m.psi,m.inv s.n,m.mu,m.mu/2^64] 4).trans (Nat.mod_eq_of_lt hu))
  · exact Word.param (name:=roots_kernel.params[2].name) (o:=24) (q:=m.packed s.n)
      (fun _ h => h) (by unfold Env.elems; rw [addr]; rfl) (fun _ => rfl)
      ((pack_get 64 [m.p,m.psi,m.inv s.n,m.mu,m.mu/2^64] 3).trans rfl)
  · exact Word.param (name:=roots_kernel.params[2].name) (o:=16) (q:=m.packed s.n)
      (fun _ h => h) (by unfold Env.elems; rw [addr]; rfl) (fun _ => rfl)
      ((pack_get 64 [m.p,m.psi,m.inv s.n,m.mu,m.mu/2^64] 2).trans (Nat.mod_eq_of_lt hv))
  · exact Word.param (name:=roots_kernel.params[2].name) (o:=8) (q:=m.packed s.n)
      (fun _ h => h) (by unfold Env.elems; rw [addr]; rfl) (fun _ => rfl)
      ((pack_get 64 [m.p,m.psi,m.inv s.n,m.mu,m.mu/2^64] 1).trans (Nat.mod_eq_of_lt hb))
  · exact Word.param (name:=roots_kernel.params[2].name) (o:=0) (q:=m.packed s.n)
      (fun _ h => h) (by unfold Env.elems; rw [addr]; rfl) (fun _ => rfl)
      ((pack_get 64 [m.p,m.psi,m.inv s.n,m.mu,m.mu/2^64] 0).trans (Nat.mod_eq_of_lt valid.2.1))
  · exact Word.param (name:=roots_kernel.params[0].name) (o:=4) (q:=s.packed)
      (fun _ h => h) (by unfold Env.elems; rw [addr]; rfl) (fun _ => rfl)
      ((pack_get 32 s.fields 1).trans (Nat.mod_eq_of_lt hn))

private theorem guard_eq (h : s.Valid) (u : Threads s.n 2) :
    taken (bit (Cmp.ge.on 32 false (x u%2^32) s.n)) = decide (s.n ≤ x u) := by
  have hn := h.n_le
  have hx := x_lt h.n_pos u
  have lt : x u < 2^32 := by omega
  rw [Nat.mod_eq_of_lt lt,ge32 lt (by omega)]

private theorem skip (h : s.Valid) (valid : m.Valid s.n) (hk : key < 2^64)
    (ht : tag < 66) (u : Threads s.n 2) (allow : ∀ l, Word.Param l → R l) (out : s.n ≤ x u) :
    let P := prog s key tag m heap
    Retired P u R W P.init (P.env u).start P.init := by
  obtain ⟨k,t,a,b,v,r,p,n⟩ := arguments (heap:=heap) h valid hk ht u
  have g := (guard_eq h u).trans (decide_eq_true out)
  refine retire (C:=roots_kernel.body)
    (path:=.block 15 [.load key,.load tag,.load (m.mu/2^64),.load (m.mu%2^64),
      .load (m.inv s.n),.load m.psi,.load m.p,.load s.n] (.branch true .exit))
    (Live.refl rfl) rfl ?_
  exact path%[1,Word.load_param k allow [],Word.load_param t allow [],
    Word.load_param a allow [],Word.load_param b allow [],Word.load_param v allow [],
    Word.load_param r allow [],Word.load_param p allow [],5,Word.load_param n allow [],
    1,congrArg some g,rfl,rfl,rfl]

private theorem power (h : s.Valid) (valid : m.Valid s.n) (ht : tag < 66)
    (u : Threads s.n 2) (allow : ∀ l, Word.Param l → R l) (hi : x u < s.n)
    (ptr : key+offset s tag (y u) < 2^64) :
    let P := prog s key tag m heap
    let exitRegs := Exponent.out (DoubleWord.limbs m.mu) m.p (m.inv s.n) (x u)
      (key+offset s tag (y u)) (root s m (y u) (x u))
    Through P u R W P.init (P.env u).start P.init exitRegs := by
  let P := prog s key tag m heap
  obtain ⟨k,t,a,b,v,r,p,n⟩ := arguments (heap:=heap) (key:=key) h valid (by omega) ht u
  have g := (guard_eq h u).trans (decide_eq_false (not_le.mpr hi))
  have hd := y_lt (by decide : 0 < 2) u
  have rx := Nat.mod_eq_of_lt (show x u < 2^32 by have := h.n_le; omega)
  have exp := (congrArg (exponentCode s.n (y u)) rx).trans (exponent_eq h hd hi)
  have eh := exponent_lt (dir:=y u) h hi
  have eq := (congrArg isZero32 exp).trans (isZero32_eq eh)
  have table := tableCode_eq h hd ht ptr
  have hp := valid.1
  by_cases zero : exponent s (y u) (x u) = 0
  · have test := eq.trans (decide_eq_true zero)
    have rt : root s m (y u) (x u) = 1 := by
      rw [root,zero,pow_zero,Nat.mod_eq_of_lt (by omega)]
    dsimp only
    rw [rt]
    refine through (C:=roots_kernel.body)
      (path:=.block 15 [.load key,.load tag,.load (m.mu/2^64),.load (m.mu%2^64),
        .load (m.inv s.n),.load m.psi,.load m.p,.load s.n] (.branch false
        (.block 14 [] (.branch true (.block 1 [] .stop))))) rfl ?_
    exact path%[1,Word.load_param k allow [],Word.load_param t allow [],
      Word.load_param a allow [],Word.load_param b allow [],Word.load_param v allow [],
      Word.load_param r allow [],Word.load_param p allow [],5,Word.load_param n allow [],
      1,congrArg some g,14,congrArg some test,1,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
      congrArg some rx,rfl,congrArg some table,True.intro]
  · have test := eq.trans (decide_eq_false zero)
    have cvt := (congrArg extend exp).trans (extend_eq eh)
    have first : Through P u R W P.init (P.env u).start P.init
        (Exponent.top (DoubleWord.limbs m.mu) m.p (m.inv s.n) (x u) (key+offset s tag (y u))
          (exponent s (y u) (x u)) m.psi 1) := by
      refine through (C:=roots_kernel.body)
        (path:=.block 15 [.load key,.load tag,.load (m.mu/2^64),.load (m.mu%2^64),
          .load (m.inv s.n),.load m.psi,.load m.p,.load s.n] (.branch false
          (.block 14 [] (.branch false (.block 2 [] .stop))))) rfl ?_
      exact path%[1,Word.load_param k allow [],Word.load_param t allow [],
        Word.load_param a allow [],Word.load_param b allow [],Word.load_param v allow [],
        Word.load_param r allow [],Word.load_param p allow [],5,Word.load_param n allow [],
        1,congrArg some g,14,congrArg some test,2,rfl,rfl,congrArg some cvt,rfl,rfl,
        rfl,rfl,rfl,rfl,congrArg some rx,rfl,congrArg some table,True.intro]
    exact first.chain (Exponent.run _ _ _ _ rfl (by omega) valid.2.1
      (by omega) (show exponent s (y u) (x u) < 2^64 by omega) valid.2.2.2.2.1)

private theorem active (h : s.Valid) (valid : m.Valid s.n) (ht : tag < 66)
    (placed : Placed heap) (adm : (call s key tag m heap).Admits roots_kernel)
    (u : Threads s.n 2) (allow : ∀ l, Word.Param l → R l) (hi : x u < s.n)
    (dest : Region heap 6 (offset s tag (y u)) 8 (2*s.n+2) (key+offset s tag (y u)))
    (can : ∀ l, Word.touches (rowEdits s tag m (y u) (x u)) l → W l) :
    let P := prog s key tag m heap
    Retired P u R W P.init (P.env u).start (Word.patch P.init (rowEdits s tag m (y u) (x u))) := by
  let P := prog s key tag m heap
  let addr := key+offset s tag (y u)
  let w := root s m (y u) (x u)
  let a := edit s tag (y u) (x u) w
  let b := edit s tag (y u) (s.n+x u) (Barrett.shoup w m.p)
  let c := edit s tag (y u) (2*s.n) (m.inv s.n)
  let d := edit s tag (y u) (2*s.n+1) (Barrett.shoup (m.inv s.n) m.p)
  let ma := a.apply P.init
  let mb := b.apply ma
  let mc := c.apply mb
  let md := d.apply mc
  have ord : Ordinary roots_kernel := ⟨fun _ => rfl,rfl,rfl⟩
  have lim := h.n_le
  have hx : x u < 2^32 := by omega
  have h₁ : x u < 2*s.n+2 := by omega
  have h₂ : s.n+x u < 2*s.n+2 := by omega
  have hd₁ := dest.lt placed (by decide) h₁
  have hd₂ := dest.lt placed (by decide) h₂
  have ptr : key+offset s tag (y u) < 2^64 := by omega
  have front := power (heap:=heap) (W:=W) h valid ht u allow hi ptr
  obtain ⟨_,_,_,_,_,_,_,n⟩ := arguments (heap:=heap) (key:=key) h valid (by omega) ht u
  have put1 : Written W P.init ma (Store (P.env u) ma .generic 8 (addr+8*x u) w) :=
    Word.store _ _ (dest.generic placed adm ord rfl u.1 u.2 (show 0 < 8 by decide) h₁)
      (fun l hl => can l ⟨a,by simp [rowEdits,a,w],hl⟩)
  have put2 : Written W ma mb (Store (P.env u) mb .generic 8 (addr+8*(s.n+x u))
      (Barrett.shoup w m.p)) :=
    Word.store _ _ (dest.generic placed adm ord rfl u.1 u.2 (show 0 < 8 by decide) h₂)
      (fun l hl => can l ⟨b,by simp [rowEdits,b,w],hl⟩)
  have hp : 0 < m.p := by have := valid.1; omega
  dsimp only [addr,w] at put1 put2
  rw [← atWord_eq hx hd₁] at put1
  have sum : s.n+x u < 2^32 := by omega
  rw [← atWord_eq sum hd₂,← Shoup.code_eq hp valid.2.1 (root_lt valid _ _),
    ← Nat.mod_eq_of_lt sum] at put2
  dsimp only [rowEdits]
  by_cases z : x u = 0
  · have h₃ : 2*s.n < 2*s.n+2 := by omega
    have h₄ : 2*s.n+1 < 2*s.n+2 := by omega
    have put3 : Written W mb mc (Store (P.env u) mc .generic 8 (addr+8*(2*s.n)) (m.inv s.n)) :=
      Word.store _ _ (dest.generic placed adm ord rfl u.1 u.2 (show 0 < 8 by decide) h₃)
        (fun l hl => can l ⟨c,by simp [rowEdits,z,c],hl⟩)
    have put4 : Written W mc md (Store (P.env u) md .generic 8 (addr+8*(2*s.n+1))
        (Barrett.shoup (m.inv s.n) m.p)) :=
      Word.store _ _ (dest.generic placed adm ord rfl u.1 u.2 (show 0 < 8 by decide) h₄)
        (fun l hl => can l ⟨d,by simp [rowEdits,z,d],hl⟩)
    dsimp only [addr] at put3 put4
    rw [← atWord_eq (by omega) (dest.lt placed (by decide) h₃),← twice_eq h] at put3
    rw [← atWord_eq (by omega) (dest.lt placed (by decide) h₄),← last_eq h,
      ← Shoup.code_eq hp valid.2.1 (inv_lt h valid)] at put4
    rw [ite_eq_left z]
    have g := (nonzero32_eq hx).trans (decide_eq_false (not_ne_iff.mpr z))
    refine front.retire (C:=roots_kernel.body)
      (path:=.block 40 [.store ma,.load s.n,.store mb] (.branch false
        (.block 39 [.load s.n,.store mc,.store md] .exit))) (Live.refl rfl) rfl ?_
    exact path%[3,put1,30,Word.load_param n allow [a],3,put2,1,congrArg some g,
      Word.load_param n allow [a,b],3,put3,33,put4,rfl,rfl,rfl]
  · rw [ite_eq_right z]
    have g := (nonzero32_eq hx).trans (decide_eq_true z)
    refine front.retire (C:=roots_kernel.body)
      (path:=.block 40 [.store ma,.load s.n,.store mb] (.branch true .exit)) (Live.refl rfl) rfl ?_
    exact path%[3,put1,30,Word.load_param n allow [a],3,put2,1,congrArg some g,rfl,rfl,rfl]

def result (s : Shape) (key tag : ℕ) (m : Modulus) (heap : List Alloc) :=
  Word.scatter (prog s key tag m heap).init (s.n*2) (edits s tag m)

theorem run (h : s.Valid) (valid : m.Valid s.n) (ht : tag < 66)
    (placed : Placed heap) (adm : (call s key tag m heap).Admits roots_kernel)
    (dest : ∀ dir < 2, Region heap 6 (offset s tag dir) 8 (2*s.n+2) (key+offset s tag dir)) :
    let P := prog s key tag m heap
    Total P 1 (fun z => Ended P z ∧ z.mem = result s key tag m heap) (initial P) := by
  have two : 0 < 2 := by decide
  refine Word.scatter_grid (idx:=Rows.index) (C:=roots_kernel.body) (extra:=fun _ => Word.Param)
    (fun _ => rfl) (by decide) ?_ (fun _ hi => cover h.n_pos hi)
    (Rows.unique two) (fun _ _ _ _ => exclusive h) ?_ ?_ ?_
  · intro i _ e he
    obtain ⟨_,_,_,rfl,_⟩ := writes (Nat.mod_lt i h.n_pos) he
    rfl
  · rintro i _ t l ⟨e,he,r,hr,rfl⟩ ⟨_,_,eq⟩
    contradiction
  · intro t hi
    have hx := (Rows.active two t).mp hi
    have eq : edits s tag m (Rows.index t) = rowEdits s tag m (y t) (x t) := by
      rw [edits,Rows.row hx,Rows.column hx]
    rw [eq]
    refine active h valid ht placed adm t (fun _ hl => .inl hl) hx (dest _ (y_lt two t)) ?_
    exact fun l hl => ⟨hi,by rw [eq]; exact hl⟩
  · intro t out
    have hk := (dest 0 two).end_le placed
    exact skip h valid (by omega) ht t (fun _ hl => .inl hl)
      (not_lt.mp fun h' => (not_lt.mpr out) ((Rows.active two t).mpr h'))

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Roots
