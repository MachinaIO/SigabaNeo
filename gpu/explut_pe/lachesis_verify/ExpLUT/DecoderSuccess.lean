import ExpLUT.DecodeCommit

/-! Totality of the instrumented decoder on its input domain. The active
lane executes all four correction rows, the CRT suffix and both classes
of store. The other 31 lanes read only parameters. -/
namespace ExpLUT
open Lachesis Lachesis.Front Replay LachesisReplayLink
set_option maxRecDepth 15000
set_option maxHeartbeats 2500000

namespace Checked

def Decoded (b : Batch) (heap : Heap) (m n : Bytes) (p : PhaseInput) (size bit : Nat) :=
  b.accepted heap = true ∧ decoder b heap m = some n ∧
  Replay.serial b heap b.order m = .ok n ∧ LachesisReplayLink.Result b heap single m n ∧
  Output p size bit (stored heap m) (stored heap n) ∧
  Output p size bit (snapshot heap m) (snapshot heap n)

variable {p : PhaseInput} {r : Arena} {heap : Heap} {m : Bytes} {code : Code}
  {fuel L : Nat} {tr : List Access}

private theorem admission (fit : p.fits) (heaps : heapOK heap) :
    (decoding p L code fuel).accepted heap = true := by
  have packed : p.packed < 256^32 := by
    unfold PhaseInput.packed
    unfold PhaseInput.fits at fit
    unfold B at *
    omega
  simp only [Batch.accepted,Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨rfl,rfl⟩,?_⟩,heaps⟩,rfl⟩,by
    change ((PTX.checkLaunchDirectives [] {grid := (1,1,1),block := (32,1,1), cluster := some (1,1,1)}).toOption == some (1,1,1)) = true
    decide +kernel⟩,rfl⟩
  change (decide (p.packed < 256^32) && (decide (1 < 256^4) && true)) = true
  rw [decide_eq_true packed]; rfl

private theorem padding {exitPC : Nat} {ct pk : Int}
    (fuelOK : 12000000 ≤ fuel) (fresh : Fresh m)
    (args : Args p (decoding p L code fuel) heap)
    (ranks : ranked (decodeRank L) code)
    (head : code.take 23 = decodeHead exitPC ct pk)
    (exit : code[exitPC]? = some (none,.exit))
    (is : List Nat) (lanes : ∀ i ∈ is, 0 < i ∧ i < 32) :
    serial (decoding p L code fuel) heap (allowDecoder heap) is m = some (heapOnly m) := by
  let b := decoding p L code fuel
  induction is with
  | nil => rfl
  | cons i is ih =>
    obtain ⟨lo,hi⟩ := lanes i List.mem_cons_self
    let e := b.env heap i
    have he : e = (b.launch heap).env b.kernel 0 i := by
      change (b.launch heap).env b.kernel (i/32) (i%32) = _
      rw [Nat.div_eq_of_lt hi,Nat.mod_eq_of_lt hi]
    have pc : e.code = code := rfl
    have path : Progress e e.start p.args := by
      refine decode_inactive e (code.drop 23) exitPC ct pk _ _ _ _ i lo hi ?_ ?_ ?_ ?_ rfl exit
        (fun x hx => (args i m fresh x hx).1)
      · rw [he]; rfl
      · rw [he]; rfl
      · rw [he]
        simp [b,decoding,Batch.launch,decodeKernel,KLaunch.env,threadEnv,sregOf,coord,pos,
          Nat.mod_eq_of_lt hi]
      · rw [pc,← head,List.take_append_drop]
    have mem : p.args.foldlM (commit (allowDecoder heap i) e (b.init heap)) m = some m := by
      suffices ∀ xs : List Access, (∀ x ∈ xs, x ∈ p.args) →
          xs.foldlM (commit (allowDecoder heap i) e (b.init heap)) m = some m from
        this _ (fun _ h => h)
      intro xs
      induction xs with
      | nil => exact fun _ => rfl
      | cons x xs ih =>
        intro sub
        rw [List.foldlM_cons,(args i m fresh x (sub x List.mem_cons_self)).2]
        exact ih (fun y hy => sub y (List.mem_cons_of_mem _ hy))
    obtain ⟨u,run,_⟩ := progress_checked (e := e) (fuel := fuel) ranks (decode_rank_bounded L)
      (accept := allowDecoder heap i) rfl path (le_trans (by decide : 6*3001 ≤ 12000000) fuelOK) mem
    rw [serial,ite_eq_left (show i < b.grid*b.dim from hi)]
    change (match drive _ e _ _ fuel _ m with
      | none => none
      | some res => serial b heap _ is res.bytes) = _
    rw [run]
    exact ih (fun j hj => lanes j (List.mem_cons_of_mem _ hj))

private theorem success {exitPC addr bit size : Nat} {ct pk : Int}
    (fuelOK : 12000000 ≤ fuel) (heaps : heapOK heap) (fresh : Fresh m)
    (fit : p.fits) (canonical : p.Canonical size) (small : bit < 256)
    (room : CoveredBytes heap (p.res+64*size) (16*size+1))
    (head : code.take 23 = decodeHead exitPC ct pk)
    (exit : code[exitPC]? = some (none,.exit))
    (budget : DecodeBudget L code tr)
    (res : DecodeResident r p (snapshot heap m) tr)
    (writes : WritesPhase p size bit tr)
    (block : DecodeBlock r (snapshot heap m) p (decodeKernel L code) tr addr bit)
    (active : let e := (decoding p L code fuel).env heap 0
              (∀ x ∈ tr, Access.backed e x) → Progress e e.start tr) :
    ∃ n, Decoded (decoding p L code fuel) heap m n p size bit := by
  let b := decoding p L code fuel
  let e := b.env heap 0
  obtain ⟨args,back,k,mem,fr,st,sn⟩ :=
    decoder_commits (fuel := fuel) block fresh res (decode_writable writes room)
  obtain ⟨u,run,_⟩ := progress_checked (e := e) (fuel := fuel) budget.1 (decode_rank_bounded L)
    (accept := allowDecoder heap 0) rfl (active back) (le_trans budget.2 fuelOK) mem
  have pass : decoder b heap m = some (heapOnly k) := by
    change serial b heap (allowDecoder heap) (List.range (31+1)) m = _
    rw [List.range_succ_eq_map,serial,ite_eq_left (show 0 < b.grid*b.dim from Nat.zero_lt_succ _)]
    change (match drive _ e _ _ fuel _ m with
      | none => none
      | some res => serial b heap _ _ res.bytes) = _
    rw [run]
    apply padding fuelOK fr args budget.1 head exit
    intro i hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    replace hj := List.mem_range.mp hj
    omega
  obtain ⟨exec,cert⟩ := checked_decoder rfl pass
  obtain ⟨_,ws,wn⟩ := replay_wait heap k
  refine ⟨_,admission fit heaps,pass,exec,cert,?_,?_⟩
  · rw [ws,st]
    exact decode_output writes canonical small _
  · rw [wn,sn]
    exact decode_output writes canonical small _

end Checked
open Checked Formula

variable {p : PhaseInput} {r : Arena} {heap : Heap} {m : Bytes} {code : Code}
  {fuel : Nat} {table : Int → Nat} {inv : Nat → Nat → Nat} {v : Nat → Nat}

theorem decoder_small_success
    (t : DecodeTail) (data : DecodeData p 4 table inv v) (nz : ∀ k, table k % B ≠ 0)
    (body : code = phaseHead 4 1289 36864 74752 ++ t.body 793 795 5120)
    (size : code.length = 1291) (exit : code[1289]? = some (none,.exit))
    (ok : t.checked 793 795 (tailMarks 4)) (math : matchesDecision 4 t)
    (fit : p.fits) (fuelOK : 12000000 ≤ fuel) (heaps : heapOK heap) (fresh : Fresh m)
    (rows : publishRows (snapshot heap m) p 64 (List.range 512) = snapshot heap m)
    (room : CoveredBytes heap (p.res+4096) 1025)
    (ready : Dense.ready r p 64 36864 74752 (snapshot heap m) t table) :
    ∃ out, Decoded (decoding p 4 code fuel) heap m out p 64 (crtByte data) := by
  obtain ⟨buf,can⟩ := dense_ready ready
  have res := decode_small_resident buf can (.refl _) (crtByte data)
  rw [rows] at res
  have space : p.res+5120 < B := by
    have := buf.result.2.2
    have := r.limit
    omega
  have block := decode_small_lanes t data can nz body exit ok math fit res
  refine success (ct := 36864) (pk := 74752) fuelOK heaps fresh fit can ?_ room ?_ exit
    (decode_small_budget body size ok p table _) res (decode_small_writes space can _ _ _) block ?_
  · unfold crtByte
    exact Nat.lt_of_le_of_lt (Bool.toNat_le _) (by decide)
  · rw [body]
    rfl
  · dsimp only
    unfold decodeTrace
    rw [List.append_assoc]
    intro back
    refine decode_small_crt _ t data can nz rfl
      (by simp only [Batch.env,Nat.zero_div,Nat.zero_mod]; rfl)
      (by simp only [Batch.env,Nat.zero_div,Nat.zero_mod]; rfl) body rfl ok math ?_
    rw [DecodeTail.trace,decode_byte math data can]
    exact back

#print axioms decoder_small_success

theorem decoder_noisy_success
    (t : DecodeTail) (data : DecodeData p 7 table inv v) (nz : ∀ k, table k % B ≠ 0)
    (body : code = phaseHead 7 2652 263424 528640 ++ t.body 1373 8 8960)
    (size : code.length = 2654) (exit : code[2652]? = some (none,.exit))
    (ok : t.checked 1373 8 (tailMarks 7)) (math : matchesDecision 7 t)
    (fit : p.fits) (fuelOK : 12000000 ≤ fuel) (heaps : heapOK heap) (fresh : Fresh m)
    (rows : publishRows (snapshot heap m) p 112 (List.range 896) = snapshot heap m)
    (room : CoveredBytes heap (p.res+7168) 1793)
    (ready : Dense.ready r p 112 263424 528640 (snapshot heap m) t table) :
    ∃ out, Decoded (decoding p 7 code fuel) heap m out p 112 (crtByte data) := by
  obtain ⟨buf,can⟩ := dense_ready ready
  have res := decode_noisy_resident buf can (.refl _) (crtByte data)
  rw [rows] at res
  have space : p.res+8960 < B := by
    have := buf.result.2.2
    have := r.limit
    omega
  have block := decode_noisy_lanes t data can nz body exit ok math fit res
  refine success (ct := 263424) (pk := 528640) fuelOK heaps fresh fit can ?_ room ?_ exit
    (decode_noisy_budget body size ok p table _) res (decode_noisy_writes space can _ _ _) block ?_
  · unfold crtByte
    exact Nat.lt_of_le_of_lt (Bool.toNat_le _) (by decide)
  · rw [body]
    rfl
  · dsimp only
    unfold decodeTrace
    rw [List.append_assoc]
    intro back
    refine decode_noisy_crt _ t data can nz rfl
      (by simp only [Batch.env,Nat.zero_div,Nat.zero_mod]; rfl)
      (by simp only [Batch.env,Nat.zero_div,Nat.zero_mod]; rfl) body rfl ok math ?_
    rw [DecodeTail.trace,decode_byte math data can]
    exact back

#print axioms decoder_noisy_success
end ExpLUT
