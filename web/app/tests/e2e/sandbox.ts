import { expect, type Page } from '@playwright/test';

export function sandbox(page: Page) {
  const panel = page.getByRole('region', { name: 'Local EVM' });
  const button = (name: string) => panel.getByRole('button', { name, exact: true });
  const result = panel.locator('.evm-result');
  const output = result.locator('output');
  const instance = panel.getByLabel('Contract instance');
  const method = panel.getByLabel('Method', { exact: true });
  const choose = async (name: string) => {
    const option = method.locator('option').filter({ hasText: new RegExp('^' + name + '\\(') });
    await method.selectOption((await option.getAttribute('value'))!);
  };
  const deploy = async (name: string) => {
    await button('Deploy ' + name).click();
    await expect(result).toContainText('Deploy ' + name + ' / Success');
    return instance.inputValue();
  };
  const action = async (name: string, read = false, status = 'Success') => {
    await (read ? button('Read') : button('Send')).click();
    await expect(result).toContainText(name + ' / ' + status);
  };
  return { panel, button, result, output, instance, choose, deploy, action };
}
