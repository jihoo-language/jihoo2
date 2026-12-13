// The live editor only colors common tokens. Keep the full TextMate grammar
// and Shiki in the static documentation build.
function grammar(patterns: Record<string, RegExp>) {
  const names = Object.keys(patterns);
  const tokens = new RegExp(Object.values(patterns).map((re) => `(${re.source})`).join('|'), 'g');
  return { names, tokens };
}

const jihoo = grammar({
  comment: /\/\/[^\n]*|\/\*[\s\S]*?(?:\*\/|$)/,
  string: /"(?:\\.|[^"\\\n])*"?|'(?:\\.|[^'\\\n])*'?/,
  keyword: /\b(?:as|break|comptime|const|continue|else|enum|export|extern|fn|for|if|impl|import|in|inout|let|loop|match|move|pub|ref|return|sink|static|struct|trait|type|unsafe|var|while)\b|=>|->/,
  type: /\b(?:[A-Z]\w*|[iu](?:8|16|32|64|128)|f32|f64|bool|str|int|never|fnptr)\b/,
  value: /\b(?:true|false|null|0[xob]\w+|[0-9][0-9_]*(?:\.[0-9][0-9_]*)?(?:[eE][+-]?[0-9_]+)?)\b/,
  call: /\b\w+(?=\()/,
});

const jhp = grammar({
  comment: /\/\/[^\r\n]*/,
  keyword: /\b(?:def|check|eval|type|fun|lam|path|implicit|explicit|if)\b|->/,
  type: /\b[A-Z]\w*\b/,
  value: /\b(?:true|false|zero|refl|[01])\b|\?/,
  call: /\b[a-z_]\w*(?=\s*\()/,
});

export function highlight(node: HTMLElement, text: string, proof: boolean) {
  const { names, tokens } = proof ? jhp : jihoo;
  const fragment = document.createDocumentFragment();
  let start = 0;
  for (const match of text.matchAll(tokens)) {
    const token = document.createElement('span');
    token.className = names.find((_, i) => match[i + 1] !== undefined)!;
    token.textContent = match[0];
    fragment.append(text.slice(start, match.index), token);
    start = match.index + match[0].length;
  }
  fragment.append(text.slice(start) + '\n');
  node.replaceChildren(fragment);
}
