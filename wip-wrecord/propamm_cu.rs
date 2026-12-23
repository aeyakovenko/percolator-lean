use litesvm::LiteSVM;
use solana_account::Account;
use solana_address::Address;
use solana_instruction::{AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_message::Message;
use solana_signer::Signer;
use solana_transaction::Transaction;

fn main() {
    let elf = std::fs::read(std::env::args().nth(1).unwrap()).unwrap();
    for n in [1usize, 2, 8] {
        let mut svm = LiteSVM::new();
        let prog = Keypair::new().pubkey();
        svm.add_program(prog, &elf).unwrap();
        let payer = Keypair::new();
        svm.airdrop(&payer.pubkey(), 10_000_000_000).unwrap();
        let mut c = vec![0u8; 272];
        c[0..4].copy_from_slice(b"MRET");
        c[176..184].copy_from_slice(&10u64.to_le_bytes());
        c[184..192].copy_from_slice(&5u64.to_le_bytes());
        c[192..200].copy_from_slice(&1_000_000u64.to_le_bytes());
        c[201] = 8;
        for k in 0..8u64 {
            let at = 208 + 8 * k as usize;
            c[at..at + 8].copy_from_slice(&(k + 1).to_le_bytes());
        }
        let ctx = Keypair::new().pubkey();
        let maker = Keypair::new().pubkey();
        svm.set_account(ctx, Account { lamports: 10_000_000, data: c, owner: prog, executable: false, rent_epoch: 0 })
            .unwrap();
        svm.set_account(maker, Account { lamports: 10_000_000, data: vec![0; 976], owner: Address::default(),
            executable: false, rent_epoch: 0 }).unwrap();
        let mut ix = vec![2u8, n as u8, 0, 0, 0, 0, 0, 0];
        ix.extend_from_slice(&7u64.to_le_bytes());
        for j in 0..n {
            ix.extend_from_slice(&[(j % 2) as u8, 0, 0, 0, 0, 0, 0, 0]);
            for w in [(8 - j) as u64, 500, 1_000_000, 500, 0] {
                ix.extend_from_slice(&w.to_le_bytes());
            }
        }
        let ins = Instruction { program_id: prog,
            accounts: vec![AccountMeta::new(ctx, false), AccountMeta::new_readonly(maker, false)], data: ix };
        let tx = Transaction::new(&[&payer], Message::new(&[ins], Some(&payer.pubkey())), svm.latest_blockhash());
        match svm.send_transaction(tx) {
            Ok(r) => {
                let a = svm.get_account(&ctx).unwrap();
                let w = |o: usize| u64::from_le_bytes(a.data[o..o + 8].try_into().unwrap());
                println!("{n} asks: {} CU; seq {}; first quote {} x {}; last {} x {}", r.compute_units_consumed, w(8),
                    w(16), w(24), w(16 + 16 * (n - 1)), w(24 + 16 * (n - 1)));
            }
            Err(e) => println!("{n} asks: {:?}", e),
        }
    }
}
