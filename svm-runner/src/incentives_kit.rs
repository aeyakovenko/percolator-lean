//! Instructions of the Incentives module, as its declared handlers take them (`Percolator/Incentives/Impl/`).
//! Each builder lists the accounts in the handler's order.
use super::*;

pub(crate) const SYS: Address = Address::new_from_array([0u8; 32]);

pub(crate) const CFG_SIZE: usize = 208;
pub(crate) const TARGET_SIZE: usize = 168;

pub(crate) const CFG_MAGIC: u32 = 0x47434E49;
/// The tag of a config whose first targets are not all added yet.
pub(crate) const CFG_BUILDING: u32 = 0x42434E49;
pub(crate) const TARGET_MAGIC: u32 = 0x54434E49;

fn pda(inc: Address, seeds: &[&[u8]]) -> Address {
    Address::find_program_address(seeds, &inc).0
}

pub(crate) fn mint_auth(inc: Address, cfg: Address) -> Address {
    pda(inc, &[b"incm", cfg.as_ref()])
}
pub(crate) fn target_of(inc: Address, cfg: Address, key: Address) -> Address {
    pda(inc, &[b"inct", cfg.as_ref(), key.as_ref()])
}
pub(crate) fn pool_of(inc: Address, target: Address, epoch: u64) -> Address {
    pda(inc, &[b"incp", target.as_ref(), &epoch.to_le_bytes()])
}
pub(crate) fn checkpoint_of(inc: Address, cfg: Address, receipt: Address) -> Address {
    pda(inc, &[b"incc", cfg.as_ref(), receipt.as_ref()])
}
pub(crate) fn applied_of(inc: Address, cfg: Address, prop: Address) -> Address {
    pda(inc, &[b"inca", cfg.as_ref(), prop.as_ref()])
}

fn words(tag: u8, values: &[u64]) -> Vec<u8> {
    let mut data = vec![tag];
    for v in values {
        data.extend_from_slice(&v.to_le_bytes());
    }
    data
}

pub(crate) struct Schedule {
    pub init_mint: u64,
    pub ramp: u64,
    pub terminal: u64,
    pub epoch_len: u64,
    pub delay: u64,
    pub max_targets: u64,
}

/// Op 0. `cfg` signs.
pub(crate) fn ix_init(inc: Address, cfg: Address, mint: Address, s: &Schedule, gov: Address, realm: Address)
    -> Instruction {
    let mut data = words(0, &[s.init_mint, s.ramp, s.terminal, s.epoch_len, s.delay, s.max_targets]);
    data.extend_from_slice(gov.as_ref());
    data.extend_from_slice(realm.as_ref());
    Instruction::new_with_bytes(inc, &data, vec![
        AccountMeta::new(cfg, true),
        AccountMeta::new_readonly(mint, false),
        AccountMeta::new_readonly(mint_auth(inc, cfg), false),
        AccountMeta::new_readonly(realm, false),
    ])
}

/// A realm of `gov` with this voting period, for tests that run no Governance program. Returns its address.
pub(crate) fn set_realm(svm: &mut LiteSVM, gov: Address, period: u64) -> Address {
    let realm = Keypair::new().pubkey();
    let mut data = vec![0u8; 88];
    data[0..4].copy_from_slice(&0x4C525647u32.to_le_bytes());
    data[40..48].copy_from_slice(&period.to_le_bytes());
    svm.set_account(realm, Account {
        lamports: 10_000_000, data, owner: gov, executable: false, rent_epoch: 0,
    }).unwrap();
    realm
}

/// A first target: its key, kind, receipt program and weight.
#[derive(Clone, Copy)]
pub(crate) struct First {
    pub key: Address,
    pub kind: u8,
    pub program: Address,
    pub weight: u64,
}

/// Op 5. `cfg` and `payer` sign. With `last`, the config becomes active and its schedule starts.
pub(crate) fn ix_add_first(inc: Address, cfg: Address, payer: Address, t: First, last: bool) -> Instruction {
    let mut data = vec![5, t.kind];
    data.extend_from_slice(t.program.as_ref());
    data.extend_from_slice(&t.weight.to_le_bytes());
    data.push(u8::from(last));
    Instruction::new_with_bytes(inc, &data, vec![
        AccountMeta::new(cfg, true),
        AccountMeta::new(target_of(inc, cfg, t.key), false),
        AccountMeta::new(payer, true),
        AccountMeta::new_readonly(SYS, false),
        AccountMeta::new_readonly(t.key, false),
    ])
}

/// Make a config with these first targets: op 0, then op 5 for each.
pub(crate) fn init_with_targets(svm: &mut LiteSVM, inc: Address, payer: &Keypair, cfg: &Keypair, mint: Address,
    s: &Schedule, gov: Address, realm: Address, targets: &[First]) {
    send_ok(svm, ix_init(inc, cfg.pubkey(), mint, s, gov, realm), payer, &[payer, cfg]);
    for (i, t) in targets.iter().enumerate() {
        let ix = ix_add_first(inc, cfg.pubkey(), payer.pubkey(), *t, i + 1 == targets.len());
        send_ok(svm, ix, payer, &[payer, cfg]);
    }
}

/// Op 1.
pub(crate) fn ix_open_pool(inc: Address, cfg: Address, target: Address, payer: Address, epoch: u64) -> Instruction {
    Instruction::new_with_bytes(inc, &words(1, &[epoch]), vec![
        AccountMeta::new(cfg, false),
        AccountMeta::new(target, false),
        AccountMeta::new(pool_of(inc, target, epoch), false),
        AccountMeta::new(payer, true),
        AccountMeta::new_readonly(SYS, false),
    ])
}

/// Op 13. The receipt's owner signs and pays.
pub(crate) fn ix_open_checkpoint(inc: Address, cfg: Address, target: Address, receipt: Address, owner: Address)
    -> Instruction {
    Instruction::new_with_bytes(inc, &[13], vec![
        AccountMeta::new_readonly(cfg, false),
        AccountMeta::new_readonly(target, false),
        AccountMeta::new(checkpoint_of(inc, cfg, receipt), false),
        AccountMeta::new_readonly(receipt, false),
        AccountMeta::new(owner, true),
        AccountMeta::new_readonly(SYS, false),
    ])
}

/// Op 2.
pub(crate) fn ix_submit(inc: Address, cfg: Address, target: Address, pool: Address, chk: Address,
    receipt: Address, owner: Address, signed: bool) -> Instruction {
    Instruction::new_with_bytes(inc, &[2, 0], vec![
        AccountMeta::new_readonly(cfg, false),
        AccountMeta::new_readonly(target, false),
        AccountMeta::new(pool, false),
        AccountMeta::new(chk, false),
        AccountMeta::new_readonly(receipt, false),
        AccountMeta::new_readonly(owner, signed),
    ])
}

/// Op 3.
pub(crate) fn ix_claim(inc: Address, cfg: Address, pool: Address, chk: Address, owner: Address, mint: Address,
    dest: Address) -> Instruction {
    Instruction::new_with_bytes(inc, &[3], vec![
        AccountMeta::new_readonly(cfg, false),
        AccountMeta::new(pool, false),
        AccountMeta::new(chk, false),
        AccountMeta::new_readonly(owner, true),
        AccountMeta::new(mint, false),
        AccountMeta::new(dest, false),
        AccountMeta::new_readonly(mint_auth(inc, cfg), false),
        AccountMeta::new_readonly(TOKEN_PROGRAM_ID, false),
    ])
}

/// Op 4: a passed proposal for a new rate.
pub(crate) fn ix_apply_rate(inc: Address, cfg: Address, prop: Address, payer: Address) -> Instruction {
    Instruction::new_with_bytes(inc, &[4], vec![
        AccountMeta::new(cfg, false),
        AccountMeta::new_readonly(prop, false),
        AccountMeta::new(applied_of(inc, cfg, prop), false),
        AccountMeta::new(payer, true),
        AccountMeta::new_readonly(SYS, false),
    ])
}

/// Op 12: a passed proposal for a new weight.
pub(crate) fn ix_apply_weight(inc: Address, cfg: Address, prop: Address, payer: Address, target: Address)
    -> Instruction {
    let mut ix = ix_apply_rate(inc, cfg, prop, payer);
    ix.data = vec![12];
    ix.accounts.push(AccountMeta::new(target, false));
    ix
}

/// Op 9: a passed proposal for the new target `key`.
pub(crate) fn ix_add_target(inc: Address, cfg: Address, prop: Address, payer: Address, key: Address) -> Instruction {
    Instruction::new_with_bytes(inc, &[9], vec![
        AccountMeta::new(cfg, false),
        AccountMeta::new_readonly(prop, false),
        AccountMeta::new(payer, true),
        AccountMeta::new_readonly(SYS, false),
        AccountMeta::new(target_of(inc, cfg, key), false),
        AccountMeta::new_readonly(key, false),
    ])
}

/// Op 8.
pub(crate) fn ix_veto_rate(inc: Address, cfg: Address, prop: Address) -> Instruction {
    Instruction::new_with_bytes(inc, &[8], vec![
        AccountMeta::new(cfg, false),
        AccountMeta::new_readonly(prop, false),
    ])
}

/// Op 10.
pub(crate) fn ix_veto_weight(inc: Address, cfg: Address, prop: Address, target: Address) -> Instruction {
    Instruction::new_with_bytes(inc, &[10], vec![
        AccountMeta::new(cfg, false),
        AccountMeta::new_readonly(prop, false),
        AccountMeta::new(target, false),
    ])
}

/// Op 11: the added target is closed to `payer`, who paid for it.
pub(crate) fn ix_veto_add(inc: Address, cfg: Address, prop: Address, target: Address, payer: Address) -> Instruction {
    let mut ix = ix_veto_weight(inc, cfg, prop, target);
    ix.data = vec![11];
    ix.accounts.push(AccountMeta::new(payer, false));
    ix
}

/// Op 6.
pub(crate) fn ix_close_checkpoint(inc: Address, cfg: Address, chk: Address, owner: Address, signed: bool,
    data: &[u8]) -> Instruction {
    Instruction::new_with_bytes(inc, data, vec![
        AccountMeta::new_readonly(cfg, false),
        AccountMeta::new(chk, false),
        AccountMeta::new(owner, signed),
    ])
}

/// Op 7.
pub(crate) fn ix_close_applied(inc: Address, applied: Address, payer: Address) -> Instruction {
    Instruction::new_with_bytes(inc, &[7], vec![
        AccountMeta::new(applied, false),
        AccountMeta::new(payer, false),
    ])
}

pub(crate) fn lamports(svm: &LiteSVM, key: &Address) -> u64 {
    svm.get_account(key).map_or(0, |a| a.lamports)
}

/// A live vault receipt (kind 0 layout) of `shares` since `start`, owned by the vault program `program`.
pub(crate) fn set_vault_receipt(svm: &mut LiteSVM, receipt: Address, program: Address, target_key: Address,
    owner: Address, shares: u64, queued: u64, start: u64) {
    let mut data = vec![0u8; 152];
    data[0..4].copy_from_slice(&0x524C5650u32.to_le_bytes());
    data[8..40].copy_from_slice(target_key.as_ref());
    data[40..72].copy_from_slice(owner.as_ref());
    data[72..80].copy_from_slice(&shares.to_le_bytes());
    data[88..96].copy_from_slice(&queued.to_le_bytes());
    data[104..112].copy_from_slice(&start.to_le_bytes());
    svm.set_account(receipt, Account {
        lamports: 10_000_000, data, owner: program, executable: false, rent_epoch: 0,
    }).unwrap();
}

/// A live cross-margin buffer receipt (kind 1) of `shares` of the pool `pool` since `start`, owned by `program`.
pub(crate) fn set_pool_receipt(svm: &mut LiteSVM, receipt: Address, program: Address, pool: Address, owner: Address,
    shares: u64, queued: u64, start: u64) {
    let mut data = vec![0u8; 128];
    data[0..4].copy_from_slice(&0x52534E49u32.to_le_bytes());
    data[8..16].copy_from_slice(&shares.to_le_bytes());
    data[16..48].copy_from_slice(pool.as_ref());
    data[48..80].copy_from_slice(owner.as_ref());
    data[88..96].copy_from_slice(&queued.to_le_bytes());
    data[104..112].copy_from_slice(&start.to_le_bytes());
    svm.set_account(receipt, Account {
        lamports: 10_000_000, data, owner: program, executable: false, rent_epoch: 0,
    }).unwrap();
}
