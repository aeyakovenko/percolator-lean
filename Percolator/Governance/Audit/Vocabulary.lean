import LeanSVM.Verify.Transaction
import LeanSVM.Verify.PromiseWords
import LeanSVM.Verify.TokenWords
import Percolator.GovernanceModule

/-!
# The words of the Governance promises
-/
set_option autoImplicit false

namespace Percolator.Governance.Audit
open LeanSVM LeanSVM.Verify Percolator.GovernanceModule

/-- Governance on chain: anyone may sign, except for addresses only Governance can sign for. -/
def governance (pid : Pubkey) (isOffCurve : IsOffCurvePda) (isProgPda : Pubkey → Prop) : Deployment :=
  .anyone pid dispatch isOffCurve isProgPda

/-- One instruction of Governance that succeeds: opcode and accounts, who signed, the data, the chain before and
    after. More accounts than these may follow. -/
structure Did (pid : Pubkey) (op : UInt8) (accounts : List Pubkey) (signers : List Pubkey) (data : ByteArray)
    (c c' : Chain) : Prop where
  step : ∃ isOffCurve isProgPda metas calls,
    EntryStep (governance pid isOffCurve isProgPda) c (.ours metas signers data calls) c' ∧
    (metas.take accounts.length).map (·.key) = accounts
  opcode : 0 < data.size ∧ byteArrayRead data 0 = op

def realmAt (c : Chain) (k : Pubkey) : GovRealm := GovRealm.readBytes (c.acctOrEmpty k).data
def proposalAt (c : Chain) (k : Pubkey) : GovProposal := GovProposal.readBytes (c.acctOrEmpty k).data
def escrowAt (c : Chain) (k : Pubkey) : VoteEscrow := VoteEscrow.readBytes (c.acctOrEmpty k).data

/-- `k` holds a realm of this program. It has lamports, so Solana does not remove it when the transaction ends. -/
def IsRealm (pid : Pubkey) (c : Chain) (k : Pubkey) : Prop :=
  (c.acctOrEmpty k).lamports ≠ 0 ∧ (c.acctOrEmpty k).owner = pid ∧ (c.acctOrEmpty k).data.size = GovRealm.size.toNat ∧
  (realmAt c k).magic = GOV_REALM_MAGIC

/-- `k` holds an escrow of this program. It has lamports, so Solana does not remove it when the transaction ends. -/
def IsEscrow (pid : Pubkey) (c : Chain) (k : Pubkey) : Prop :=
  (c.acctOrEmpty k).lamports ≠ 0 ∧ (c.acctOrEmpty k).owner = pid ∧ (c.acctOrEmpty k).data.size = VoteEscrow.size.toNat ∧
  (escrowAt c k).magic = GOV_ESCROW_MAGIC

/-- `k` holds a proposal of this program. It has lamports, so Solana does not remove it when the transaction ends. -/
def IsProposal (pid : Pubkey) (c : Chain) (k : Pubkey) : Prop :=
  (c.acctOrEmpty k).lamports ≠ 0 ∧ (c.acctOrEmpty k).owner = pid ∧
  (c.acctOrEmpty k).data.size = GovProposal.size.toNat ∧ (proposalAt c k).magic = GOV_PROP_MAGIC

/-- Apart from these accounts, everything is as before. -/
def OnlyChanges (c c' : Chain) (changed : List Pubkey) : Prop :=
  ∀ k, k ∉ changed → c'.acctOrEmpty k = c.acctOrEmpty k

/-- Of this account only the data changes, not its size. -/
def OnlyData (c c' : Chain) (k : Pubkey) : Prop :=
  c'.acctOrEmpty k = { c.acctOrEmpty k with data := (c'.acctOrEmpty k).data } ∧
  (c'.acctOrEmpty k).data.size = (c.acctOrEmpty k).data.size

/-- A usual call of an opcode with these accounts: no account twice, the first data byte, and sizes within the limits
    of Solana. The accounts in `written` are passed writable. More accounts may follow. -/
structure UsualCall (c : Chain) (op : UInt8) (accounts written signers : List Pubkey) (metas : List TxAccMeta)
    (data : ByteArray) : Prop where
  bounds : AgaveTxBounds c metas signers data
  names : (metas.take accounts.length).map (·.key) = accounts
  distinct : accounts.Nodup
  sizes : ∀ k ∈ accounts, (c.acctOrEmpty k).data.size ≤ MAX_ACCOUNT_DATA_LEN.toNat
  writable : ∀ k ∈ written, metaIsWritable metas k = true
  opcode : byteArrayRead data 0 = op

/-- Every call of the opcode with these inputs succeeds, whatever the called programs do that Solana allows. -/
def Accepted (pid : Pubkey) (op : UInt8) (signers : List Pubkey) (metas : List TxAccMeta) (data : ByteArray)
    (c : Chain) : Prop :=
  ∀ d : Attempt dispatch op 0, d.c = c → d.pid = pid → d.sg = signers → d.metas = metas → d.ix = data → d.ok

end Percolator.Governance.Audit
