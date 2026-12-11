//! Reads a SPARQL query on standard input and prints the optimized query.
//! `--set` treats the query as if duplicates did not matter (`Options::set_semantics`).
use std::io::Read;

fn main() {
    let set_semantics = std::env::args().any(|a| a == "--set");
    let mut query = String::new();
    std::io::stdin()
        .read_to_string(&mut query)
        .expect("read stdin");
    match sparql_optimizer::optimize_str(&query, sparql_optimizer::Options { set_semantics }) {
        Ok(q) => println!("{q}"),
        Err(e) => {
            eprintln!("error: {e}");
            std::process::exit(1);
        }
    }
}
