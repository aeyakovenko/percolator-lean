// Stands in for Percolator: TradeWithMatcher's account order, and the matcher call with the bytes after the head.
use pinocchio::{account_info::AccountInfo, entrypoint, instruction::{AccountMeta, Instruction}, program::invoke,
    pubkey::Pubkey, ProgramResult};
entrypoint!(process);
fn process(_id: &Pubkey, a: &[AccountInfo], data: &[u8]) -> ProgramResult {
    let metas = [AccountMeta::new(a[5].key(), true, false), AccountMeta::new(a[3].key(), false, false),
        AccountMeta::new(a[6].key(), false, false)];
    invoke(&Instruction { program_id: a[4].key(), accounts: &metas, data: &data[20..] }, &[&a[5], &a[3], &a[6]])
}
