// Short, complete programs. The playground build checks each result with the
// same WebAssembly compiler that runs in the browser.
export type Sample = {
  title: string;
  file: string;
  hint?: string;
  code: string;
  output: string;
  error?: boolean;
};

export const samples: Sample[] = [
  {
    title: 'Hello, world',
    file: 'hello.jh',
    hint: 'Change the name inside greet() and run the program again.',
    code: `fn greet(name: str) -> String {
    "Hello, " + name + "!"
}

fn main() {
    println(greet("jihoo2"))
}`,
    output: 'Hello, jihoo2!',
  },
  {
    title: 'Ownership',
    file: 'ownership.jh',
    hint: 'The & in the call tells you that add_one can change the vector.',
    code: `fn add_one(inout xs: Vec(i64)) {
    for i in 0..xs.len() {
        xs[i] += 1
    }
}

fn main() {
    var values = [3, 5, 8].to_vec()
    add_one(&values)
    println(values)
}`,
    output: '[4, 6, 9]',
  },
  {
    title: 'Pattern matching',
    file: 'match.jh',
    hint: 'Replace "42" with "fox" to try the None branch.',
    code: `fn main() {
    let number = "42".parse_int()
    match number {
        Some(n) => println(n * 2)
        None => println("Not a number")
    }
}`,
    output: '84',
  },
  {
    title: 'Borrow checker',
    file: 'borrow.jh',
    hint: 'This one fails on purpose. Move println(first) above the second push to fix it.',
    code: `fn main() {
    var names = Vec(String).new()
    names.push("Ada")
    let first = names[0]
    names.push("Lin")
    println(first)
}`,
    output: '`names` is changed here while it is borrowed',
    error: true,
  },
];
