const feedback = new WeakMap<HTMLButtonElement, { label: string; timer: number }>();

// A second click may copy a different example before the first message clears.
export async function copy(button: HTMLButtonElement, source: HTMLElement) {
  const text = source instanceof HTMLTextAreaElement ? source.value : source.innerText.replace(/\n$/, '');
  let message = 'Copied';
  try {
    await navigator.clipboard.writeText(text);
  } catch {
    if (source instanceof HTMLTextAreaElement) {
      source.focus({ preventScroll: true });
      source.select();
    } else {
      window.getSelection()?.selectAllChildren(source);
    }
    message = 'Copy manually';
  }
  const pending = feedback.get(button);
  clearTimeout(pending?.timer);
  const label = pending?.label ?? button.ariaLabel ?? button.textContent ?? 'Copy';
  button.dataset.feedback = message;
  button.ariaLabel = message;
  const timer = window.setTimeout(() => {
    feedback.delete(button);
    delete button.dataset.feedback;
    button.ariaLabel = label;
  }, 1600);
  feedback.set(button, { label, timer });
}
